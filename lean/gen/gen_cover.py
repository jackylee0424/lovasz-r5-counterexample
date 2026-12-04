"""Generate the Lean data and certificate files for Fact 2 (every 4-deletion keeps nu = 33).

    python gen_cover.py

Reads ../../public/torus7-hypergraph.json (the witness) and ../../public/torus7-seeds.json
(independent 33-sets), and writes
  ../Lovasz5/HyperData.lean   hyperedge table (verbatim from the JSON), parts, packed tables
  ../Lovasz5/AutData.lean     5 generating automorphisms and the words used for the reduction
  ../Lovasz5/CoverCert/*.lean the covering certificates, one theorem per (anchor, rep)
  ../Lovasz5/CoverAll.lean    their combination
Everything written here is untrusted: Lean re-checks it.
"""
import hashlib
import json
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
# the witness files: targets/lovasz-r5/public/ in the research repo, the repo root in the public repo
PUB = next(d for d in (HERE.parent.parent / "public", HERE.parent.parent)
           if (d / "torus7-hypergraph.json").exists())
LEAN = HERE.parent / "Lovasz5"

# ------------------------------------------------------------------ witness
RAW = (PUB / "torus7-hypergraph.json").read_bytes().replace(b"\r\n", b"\n")
SHA = hashlib.sha256(RAW).hexdigest()
W = json.loads(RAW)
HE = W["edges"]
assert len(HE) == 98 and all(len(e) == 5 for e in HE)
labels = sorted({l for e in HE for l in e})
assert labels == list(range(245))
PART = [None] * 245
ENDS = [[] for _ in range(245)]
for v, e in enumerate(HE):
    for i, l in enumerate(e):
        assert PART[l] in (None, i)
        PART[l] = i
        ENDS[l].append(v)
assert all(len(x) == 2 for x in ENDS)
ADJ = [set() for _ in range(98)]
for p, q in ENDS:
    ADJ[p].add(q)
    ADJ[q].add(p)


def vid(x, y, j):
    return 49 * j + 7 * (x % 7) + (y % 7)


def coords(v):
    return (v % 49) // 7, v % 7, v // 49


# the formula graph agrees with the witness
for v in range(98):
    x, y, j = coords(v)
    if j == 0:
        nb = {vid(x, y, 1), vid(x + 1, y, 0), vid(x - 1, y, 0), vid(x, y + 1, 0), vid(x, y - 1, 0)}
    else:
        nb = {vid(x, y, 0)} | {vid(x + a, y + b, 1) for a in (2, -2) for b in (2, -2)}
    assert nb == ADJ[v], v

EID = {frozenset(ENDS[l]): l for l in range(245)}

# ------------------------------------------------------------------ automorphisms
GEN_MAPS = [
    lambda x, y, j: (x + 1, y, j),                          # translation
    lambda x, y, j: (x, y + 1, j),                          # translation
    lambda x, y, j: (-y, x, j),                             # quarter turn
    lambda x, y, j: (y, x, j),                              # reflection
    lambda x, y, j: (2 * x + 2 * y, 2 * x - 2 * y, 1 - j),  # layer swap
]


def rho_of(fn):
    return tuple(vid(*fn(*coords(v))) for v in range(98))


def pi_of(rho):
    return tuple(EID[frozenset((rho[ENDS[l][0]], rho[ENDS[l][1]]))] for l in range(245))


GENS = []
for fn in GEN_MAPS:
    rho = rho_of(fn)
    assert sorted(rho) == list(range(98))
    for p, q in ENDS:
        assert rho[q] in ADJ[rho[p]]
    pi = pi_of(rho)
    sigma = [None] * 245
    for l in range(245):
        sigma[pi[l]] = l
    GENS.append((rho, pi, tuple(sigma)))


def compose(a, b):
    """a after b, as in Lean `Aut.comp`."""
    return (tuple(a[0][b[0][v]] for v in range(98)), tuple(a[1][b[1][l]] for l in range(245)),
            tuple(b[2][a[2][l]] for l in range(245)))


IDENT = (tuple(range(98)), tuple(range(245)), tuple(range(245)))
# BFS: WORD[rho] for every group element; word [g1, ..., gn] means gen g1 after ... after gen gn
WORD = {IDENT[0]: []}
ELT = {IDENT[0]: IDENT}
frontier = [IDENT]
while frontier:
    nxt = []
    for h in frontier:
        for gi, gen in enumerate(GENS):
            k = compose(gen, h)
            if k[0] not in WORD:
                WORD[k[0]] = [gi] + WORD[h[0]]
                ELT[k[0]] = k
                nxt.append(k)
    frontier = nxt
GROUP = list(ELT.values())
assert len(GROUP) == 784, len(GROUP)

# edge orbits and anchors
orbit_of, ANCHORS = {}, []
for l in range(245):
    if l not in orbit_of:
        ANCHORS.append(l)
        for h in GROUP:
            orbit_of.setdefault(h[1][l], l)
assert ANCHORS == [0, 4]
# stage 1: for each edge e, an element h with pi_h(anchor) = e, i.e. sigma_h(e) = anchor
W1 = []
for e in range(245):
    a = orbit_of[e]
    h = min((h for h in GROUP if h[1][a] == e), key=lambda h: len(WORD[h[0]]))
    assert h[2][e] == a
    W1.append(WORD[h[0]])
# stage 2: stabiliser orbits
REPS, W2 = {}, {}
for a in ANCHORS:
    stab = [h for h in GROUP if h[1][a] == a]
    rep_of = {}
    for l in range(245):
        if l not in rep_of:
            for h in stab:
                rep_of.setdefault(h[1][l], l)
    REPS[a] = sorted(set(rep_of.values()))
    W2[a] = []
    for e in range(245):
        r = rep_of[e]
        h = min((h for h in stab if h[1][r] == e), key=lambda h: len(WORD[h[0]]))
        assert h[2][e] == r and h[2][a] == a
        W2[a].append(WORD[h[0]])

# ------------------------------------------------------------------ family and covers
seeds = json.loads((PUB / "torus7-seeds.json").read_bytes())["seeds"]
fam = set()
for s in seeds:
    S = [vid(*t) for t in s]
    assert len(set(S)) == 33
    for h in GROUP:
        fam.add(tuple(sorted(h[0][v] for v in S)))
FAM = sorted(fam)
for m in FAM:
    ms = set(m)
    assert all(not (ADJ[v] & ms) for v in m)
NF = len(FAM)
AV = np.ones((NF, 245), dtype=bool)
for i, m in enumerate(FAM):
    for v in m:
        for l in HE[v]:
            AV[i, l] = False


def covers(members, a, r):
    avs = AV[members]
    if not (avs[:, a].all() and avs[:, r].all()):
        return False
    for e2 in range(245):
        sel = avs[avs[:, e2]]
        if not sel.any(0).all():
            return False
    return True


def greedy(a, r):
    """Greedy pair cover: members avoiding a and r such that every pair (e2, e3) is avoided."""
    cand = np.nonzero(AV[:, a] & AV[:, r])[0]
    X = AV[cand].astype(np.float32)
    U = np.triu(np.ones((245, 245), dtype=np.float32))
    chosen = []
    while U.any():
        cov = ((X @ U) * X).sum(1)
        k = int(cov.argmax())
        if cov[k] == 0:
            raise SystemExit(f"cannot cover ({a}, {r})")
        chosen.append(int(cand[k]))
        xk = X[k].astype(bool)
        U[np.ix_(xk, xk)] = 0
    for c in list(reversed(chosen)):          # drop redundant members
        rest = [d for d in chosen if d != c]
        if covers(rest, a, r):
            chosen = rest
    assert covers(chosen, a, r)
    return chosen


# ------------------------------------------------------------------ Lean writers
def packed(fields, width):
    n = 0
    for i, f in enumerate(fields):
        assert 0 <= f < 1 << width
        n |= f << (width * i)
    return n


def write(path, lines):
    path.write_text("\n".join(lines), encoding="utf-8", newline="\n")


def write_hyperdata():
    inc = [sum(1 << l for l in HE[v]) for v in range(98)]
    lines = ["-- Generated by gen/gen_cover.py from public/torus7-hypergraph.json. Do not edit.",
             f"-- sha256 of the JSON (LF line endings): {SHA}", "",
             "namespace Lovasz5", "",
             "/-- The 98 hyperedges of `torus7-hypergraph.json`, verbatim (its `edges` field): entry `i`",
             "of hyperedge `v` is the label of its vertex in part `i`. The labels are `0, ..., 244`. -/",
             "def hyperedgeData : List (List Nat) := ["]
    rows = [json.dumps(e, separators=(",", ":")) for e in HE]
    for k in range(0, 98, 7):
        lines.append("  " + ", ".join(rows[k:k + 7]) + ("," if k + 7 < 98 else ""))
    lines += ["]", "",
              "/-- The part of each label `0, ..., 244`: the position at which it occurs in the",
              "hyperedges (checked in `Witness.lean`). -/",
              "def partData : List Nat := ["]
    for k in range(0, 245, 35):
        lines.append("  " + ", ".join(str(p) for p in PART[k:k + 35]) + ("," if k + 35 < 245 else ""))
    lines += ["]", "",
              "/-- `hyperedgeData`, packed: entry `i` of hyperedge `v` in bits `8(5v + i)` (checked). -/",
              f"def eData : Nat := 0x{packed([l for e in HE for l in e], 8):x}", "",
              "/-- The labels of hyperedge `v` as a 245-bit mask, in bits `245v` (checked). -/",
              f"def incData : Nat := 0x{packed(inc, 245):x}", "", "end Lovasz5", ""]
    write(LEAN / "HyperData.lean", lines)


def word_field(w):
    assert len(w) <= 8 and all(0 <= g < 5 for g in w)
    return packed([g + 1 for g in w], 3)


def write_autdata():
    rho = packed([GENS[g][0][v] for g in range(5) for v in range(98)], 7)
    pi = packed([GENS[g][1][l] for g in range(5) for l in range(245)], 8)
    sig = packed([GENS[g][2][l] for g in range(5) for l in range(245)], 8)
    lines = ["-- Generated by gen/gen_cover.py. Do not edit.",
             "-- Untrusted data: every property used is re-checked in Fact2.lean.", "",
             "namespace Lovasz5.Aut", "",
             "/-- Five automorphisms of the witness. Hyperedge maps `rho g` (7-bit fields). -/",
             f"def rhoData : Nat := 0x{rho:x}", "",
             "/-- The label maps `pi g` (8-bit fields). -/",
             f"def piData : Nat := 0x{pi:x}", "",
             "/-- Their inverses `sig g` (8-bit fields). -/",
             f"def sigData : Nat := 0x{sig:x}", "",
             "/-- For each label `e`, a word (3-bit digits `g + 1`) whose `sig` maps `e` to 0 or 4. -/",
             f"def w1Data : Nat := 0x{packed([word_field(w) for w in W1], 24):x}", "",
             "/-- For each label `e`, a word fixing label 0 whose `sig` maps `e` into `reps0`. -/",
             f"def w2Data0 : Nat := 0x{packed([word_field(w) for w in W2[0]], 24):x}", "",
             "/-- For each label `e`, a word fixing label 4 whose `sig` maps `e` into `reps4`. -/",
             f"def w2Data4 : Nat := 0x{packed([word_field(w) for w in W2[4]], 24):x}", "",
             "/-- Orbit representatives for the stabiliser of label 0. -/",
             "def reps0 : List Nat := " + json.dumps(REPS[0]).replace(" ", ""), "",
             "/-- Orbit representatives for the stabiliser of label 4. -/",
             "def reps4 : List Nat := " + json.dumps(REPS[4]).replace(" ", ""), "",
             "end Lovasz5.Aut", ""]
    write(LEAN / "AutData.lean", lines)


def write_covers(COVER, per_file=8):
    keys = sorted(COVER)
    files = [keys[i:i + per_file] for i in range(0, len(keys), per_file)]
    (LEAN / "CoverCert").mkdir(exist_ok=True)
    for old in (LEAN / "CoverCert").glob("*.lean"):
        old.unlink()
    names = []
    for fi, ks in enumerate(files):
        mod = f"C{fi:02d}"
        names.append(mod)
        lines = ["-- Generated by gen/gen_cover.py. Do not edit.",
                 "-- Each member is 33 hyperedge indices (7 bits each); Lean re-checks everything.",
                 "import Lovasz5.CoverCompute", "", "namespace Lovasz5.Cover", ""]
        for (a, r) in ks:
            ms = COVER[(a, r)]
            D = packed([packed(list(m), 7) for m in ms], 231)
            lines += [f"theorem cover_{a}_{r} : coverOK {a} {r} {len(ms)} 0x{D:x} = true := by",
                      "  decide +kernel", ""]
        lines += ["end Lovasz5.Cover", ""]
        write(LEAN / "CoverCert" / f"{mod}.lean", lines)
    lines = ["-- Generated by gen/gen_cover.py. Do not edit.",
             "import Lovasz5.ListAll"] + [f"import Lovasz5.CoverCert.{m}" for m in names] + [
             "import Lovasz5.AutData", "", "namespace Lovasz5.Cover", ""]
    for a in ANCHORS:
        reps = REPS[a]
        lst = "[" + ", ".join(map(str, reps)) + "]"
        term = "forall_mem_nil'"
        for r in reversed(reps):
            n = len(COVER[(a, r)])
            term = f"forall_mem_cons' ⟨{n}, _, cover_{a}_{r}⟩\n    ({term})"
        lines += [f"theorem covers{a} : ∀ r ∈ Aut.reps{a}, ∃ n D, coverOK {a} r n D = true :=",
                  f"  show ∀ r ∈ ({lst} : List Nat), ∃ n D, coverOK {a} r n D = true from",
                  f"    {term}", ""]
    lines += ["end Lovasz5.Cover", ""]
    write(LEAN / "CoverAll.lean", lines)
    return names


if __name__ == "__main__":
    t = time.time()
    print(f"group 784, anchors {ANCHORS}, reps {[len(REPS[a]) for a in ANCHORS]}, family {NF}")
    COVER = {}
    for a in ANCHORS:
        for r in REPS[a]:
            COVER[(a, r)] = [FAM[i] for i in greedy(a, r)]
    sizes = [len(v) for v in COVER.values()]
    print(f"{len(COVER)} covers, sizes {min(sizes)}..{max(sizes)}, total {sum(sizes)} members, "
          f"{time.time() - t:.0f}s")
    write_hyperdata()
    write_autdata()
    names = write_covers(COVER)
    print("wrote HyperData.lean, AutData.lean, CoverAll.lean and", len(names), "CoverCert files")
