#!/usr/bin/env python3
"""Standalone check: an explicit counterexample to Lovász's 1975 conjecture at r = 5.

Python 3.8+, standard library only.
    python3 check_torus7.py                      full check (uses torus7-seeds.json)
    python3 check_torus7.py --selftest           also run negative controls
    python3 check_torus7.py --write-witness F    write the hypergraph as JSON

THE CLAIM
  Lovász (1975): every r-partite r-uniform hypergraph H with at least one edge
  has a set of at most r - 1 vertices whose deletion lowers the matching
  number nu(H). Below is an H with r = 5 in which deleting ANY 4 vertices
  leaves nu unchanged.

THE GRAPH G (98 vertices)
  Vertices are (x, y, j) with x, y in Z/7 and layer j in {0, 1}.
    (x, y, 0) ~ (x, y, 1)                                   (rungs)
    (x, y, 0) ~ (x +- 1, y, 0), (x, y +- 1, 0)               (layer 0)
    (x, y, 1) ~ (x + 2, y +- 2, 1), (x - 2, y +- 2, 1)       (layer 1)
  G is 5-regular. Give it the explicit proper 5-edge-colouring below. H is
  then the line hypergraph:
    - its vertices are the 245 edges of G, in 5 parts by colour;
    - each vertex of G gives one hyperedge, made of its 5 edges.
  Consequences:
    - matchings of H are exactly the independent sets of G, so
      nu(H) = alpha(G);
    - deleting 4 hypergraph vertices (4 edges F of G) removes exactly the
      hyperedges at the endpoints V(F), so nu(H - S) = alpha(G - V(F)).
  So the claim is:
      alpha(G) = 33, and alpha(G - V(F)) = 33 for every set F of 4 edges.
  A smaller deletion is contained in a 4-set, and deleting more never
  raises nu.

WHAT IS CHECKED (exact integer arithmetic throughout)
  1. G is simple and 5-regular, and the colouring is proper, so H is
     5-partite and 5-uniform.
  2. 784 explicit maps are automorphisms of G (each checked edge by edge):
     - (x, y, j) -> (s(x, y) + t, j), with s one of the 8 symmetries of the
       square ((x, y) -> (+-x, +-y) or (+-y, +-x)) and t a translation;
     - the same composed with the layer swap
       (x, y, j) -> (2x + 2y, 2x - 2y, 1 - j).
  3. alpha(G) <= 33, by the following argument plus a finite enumeration.
     Suppose I is independent with |I| = 34.
     (a) The layer swap is an automorphism, so we may assume
         |I0| >= 17, where I0 is I restricted to layer 0.
     (b) Each layer-0 row {(x, y0, 0)} is a 7-cycle, so it holds at most 3
         points of I0. Since 17 > 2 * 7, some row holds exactly 3. Every
         independent 3-set of a 7-cycle is a rotation of {0, 2, 4}. A
         translation therefore moves it to row y = 0 with x in {0, 2, 4}.
     (c) Enumerate every independent set I0 of layer 0 (a 7 x 7 torus grid)
         whose row 0 is exactly {0, 2, 4} and with |I0| >= 17.
     (d) I1 avoids the cells of I0 (rungs). Layer 1 is also a 7 x 7 torus
         grid, in the coordinates u = 2(x + y), v = 2(x - y). For each I0,
         compute the largest independent set of layer 1 on the free cells
         exactly. This is a row-by-row dynamic programme over the 7-cycles
         v = const; rows and columns give a quick upper bound first.
         Check that |I0| + that maximum is <= 33 in every case.
     alpha(G) >= 33 holds because the certificate's sets are independent of
     size 33.
  4. For every 4-edge set F, some independent 33-set avoids V(F).
     - The certificate gives seeds. Their images under the 784 automorphisms
       form a family, and every member is re-checked here.
     - Every F containing the representative of some edge orbit must miss
       some member. That covers all F: map one edge of F to its orbit
       representative by an automorphism g; a member avoiding gF, pulled
       back by g^-1, avoids F.
     - As a symmetry-free cross-check, 20,000 random F are also checked
       directly.
  The certificate is untrusted input. Every set in it is re-checked, so a
  bad certificate can only make the check fail, never pass wrongly. (A
  certificate with sets removed may still pass, if the remaining sets still
  cover every F.)

  Run with plain `python3`, not `python3 -O`: the checks use assert, and the
  program refuses to run when asserts are disabled.
"""
import hashlib
import itertools
import json
import random
import sys
import time
from pathlib import Path

T0 = time.time()


class LargeIndependentSet(Exception):
    """Raised by alpha_upper when an independent set of the target size exists."""


def say(msg):
    print(f"[{time.time() - T0:6.1f}s] {msg}", flush=True)


def popcount(m):
    return bin(m).count("1")


# ---------------------------------------------------------------- the graph
V = [(x, y, j) for j in (0, 1) for x in range(7) for y in range(7)]
VID = {v: i for i, v in enumerate(V)}


def vid(x, y, j):
    return VID[(x % 7, y % 7, j)]


def neighbours(x, y, j):
    out = [(x, y, 1 - j)]
    if j == 0:
        out += [(x + 1, y, 0), (x - 1, y, 0), (x, y + 1, 0), (x, y - 1, 0)]
    else:
        out += [(x + 2, y + 2, 1), (x + 2, y - 2, 1), (x - 2, y + 2, 1), (x - 2, y - 2, 1)]
    return [vid(*w) for w in out]


ADJ = [neighbours(*v) for v in V]
EDGES = sorted({(min(p, q), max(p, q)) for p in range(98) for q in ADJ[p]})
EDGESET = set(EDGES)
NB = [sum(1 << q for q in ADJ[p]) for p in range(98)]

# Colouring rule, with t = x + 2y mod 7:
#   - an in-layer edge joins t to t +- 1 or t +- 2;
#   - the edge {t, t+1} gets C1[t], and the edge {t, t+2} gets C2[t];
#   - the rung at t gets C3[t].
C1, C2, C3 = (0, 1, 0, 1, 0, 1, 2), (3, 2, 2, 3, 3, 4, 4), (1, 3, 4, 4, 4, 2, 0)


def colour(p, q):
    (x1, y1, j1), (x2, y2, j2) = V[p], V[q]
    t1, t2 = (x1 + 2 * y1) % 7, (x2 + 2 * y2) % 7
    if j1 != j2:
        if t1 != t2:
            raise AssertionError("rung joins different t")
        return C3[t1]
    return {1: C1[t1], 6: C1[t2], 2: C2[t1], 5: C2[t2]}[(t2 - t1) % 7]


def check_basic():
    assert len(V) == 98 and len(EDGES) == 245
    for p in range(98):
        assert len(set(ADJ[p])) == 5 and p not in ADJ[p], "not simple 5-regular"
    col = {e: colour(*e) for e in EDGES}
    for p in range(98):
        assert sorted(col[(min(p, q), max(p, q))] for q in ADJ[p]) == [0, 1, 2, 3, 4], "colouring not proper"
    return col


# ---------------------------------------------------------- automorphisms
SQUARE = [lambda x, y: (x, y), lambda x, y: (-x, y), lambda x, y: (x, -y), lambda x, y: (-x, -y),
          lambda x, y: (y, x), lambda x, y: (-y, x), lambda x, y: (y, -x), lambda x, y: (-y, -x)]


def build_group():
    group = []
    for s in SQUARE:
        for a in range(7):
            for b in range(7):
                g0, g1 = [], []
                for (x, y, j) in V:
                    sx, sy = s(x, y)
                    g0.append(vid(sx + a, sy + b, j))
                    sx, sy = s(2 * x + 2 * y, 2 * x - 2 * y)
                    g1.append(vid(sx + a, sy + b, 1 - j))
                group += [g0, g1]
    for g in group:
        assert sorted(g) == list(range(98)), "not a permutation"
        for p, q in EDGES:
            assert (min(g[p], g[q]), max(g[p], g[q])) in EDGESET, "not an automorphism"
    assert len({tuple(g) for g in group}) == 784
    assert len({g[0] for g in group}) == 98, "not vertex-transitive"
    eid = {e: i for i, e in enumerate(EDGES)}
    anchors, seen = [], set()
    for i, (p, q) in enumerate(EDGES):
        if i not in seen:
            anchors.append(i)
            seen |= {eid[(min(g[p], g[q]), max(g[p], g[q]))] for g in group}
    return group, anchors


# ------------------------------------------------------ alpha <= 33 (step 3)
def rot(s):
    return ((s << 1) | (s >> 6)) & 127


IND7 = [s for s in range(128) if not s & rot(s)]          # independent sets of the 7-cycle
SUB_IND = [[s for s in IND7 if s & ~m == 0] for m in range(128)]
ROWMAX = [max(popcount(s) for s in SUB_IND[m]) for m in range(128)]


def grid_alpha_exact(rows):
    """Exact alpha of the 7x7 torus grid restricted to free cells.

    rows[v] is a 7-bit mask over u: the free cells of row v. Rows are 7-cycles
    in u; cell (u, v) ~ (u, v +- 1). Cyclic DP over v with row 0 fixed.
    """
    best = -1
    for s0 in SUB_IND[rows[0]]:
        cur = {s0: popcount(s0)}
        for v in range(1, 7):
            nxt = {}
            for s in SUB_IND[rows[v]]:
                b = max((val for t, val in cur.items() if not s & t), default=None)
                if b is not None:
                    nxt[s] = b + popcount(s)
            cur = nxt
        for t, val in cur.items():
            if not t & s0 and val > best:
                best = val
    return best


def transpose(rows):
    return tuple(sum(((rows[v] >> u) & 1) << v for v in range(7)) for u in range(7))


# layer-1 cell (u, v) sits at (x, y) = (2u + 2v, 2u - 2v)
UV2XY = [[((2 * u + 2 * v) % 7, (2 * u - 2 * v) % 7) for u in range(7)] for v in range(7)]


def check_layer1_coordinates():
    # (u, v) -> (u +- 1, v) and (u, v +- 1) must be exactly the layer-1 steps
    for v in range(7):
        for u in range(7):
            x, y = UV2XY[v][u]
            nb = {UV2XY[v][(u + 1) % 7], UV2XY[v][(u - 1) % 7], UV2XY[(v + 1) % 7][u], UV2XY[(v - 1) % 7][u]}
            assert nb == {((x + dx) % 7, (y + dy) % 7) for dx in (2, -2) for dy in (2, -2)}
    assert len({UV2XY[v][u] for u in range(7) for v in range(7)}) == 49


def alpha_upper(target=34):
    """Prove alpha(G) < target by steps 3(a)-(d); raise LargeIndependentSet if a set of size target exists."""
    half = (target + 1) // 2      # step (a): one layer holds >= half points
    assert half > 14              # step (b) needs half > 2 * 7
    check_layer1_coordinates()
    # (b): independent 3-sets of C7 are the 7 rotations of {0, 2, 4}
    triples = [s for s in IND7 if popcount(s) == 3]
    base = 0b0010101
    assert sorted(triples) == sorted({base if k == 0 else ((base << k) | (base >> (7 - k))) & 127 for k in range(7)})
    # (c) + (d)
    patterns = dp_calls = 0
    memo = {}

    def rows_free_layer1(I0rows):
        return tuple(sum(1 << u for u in range(7) if not (I0rows[UV2XY[v][u][1]] >> UV2XY[v][u][0]) & 1)
                     for v in range(7))

    def dfs(rows, size):
        nonlocal patterns, dp_calls
        y = len(rows)
        if y == 7:
            if not rows[6] & rows[0] and size >= half:
                patterns += 1
                need = target - size
                free = rows_free_layer1(rows)
                if sum(ROWMAX[m] for m in free) < need or sum(ROWMAX[m] for m in transpose(free)) < need:
                    return
                if free not in memo:
                    dp_calls += 1
                    memo[free] = grid_alpha_exact(free)
                if memo[free] >= need:
                    raise LargeIndependentSet(f"independent set of size {size + memo[free]} exists: {rows}")
            return
        if size + 3 * (7 - y) < half:
            return
        for s in SUB_IND[127]:
            if not s & rows[-1]:
                dfs(rows + [s], size + popcount(s))

    dfs([base], 3)
    return patterns, dp_calls


# ----------------------------------------------- deletion check (step 4)
def load_family(seeds, group):
    family = set()
    for s in seeds:
        if len(s) != 33 or len({tuple(v) for v in s}) != 33:
            raise AssertionError("seed is not a 33-set")
        S = [vid(*v) for v in s]
        if any(not (0 <= v[0] < 7 and 0 <= v[1] < 7 and v[2] in (0, 1)) for v in s):
            raise AssertionError("bad coordinates")
        if any((min(p, q), max(p, q)) in EDGESET for p, q in itertools.combinations(S, 2)):
            raise AssertionError("seed not independent")
        for g in group:
            family.add(sum(1 << g[p] for p in S))
    family = sorted(family)
    for m in family:
        assert popcount(m) == 33 and all(not (m >> p) & 1 or not m & NB[p] for p in range(98))
    return family


def deletion_check(family, anchors):
    """Return (number of anchored F checked, first uncovered F or None)."""
    K = len(family)
    inset = [0] * 98
    for k, m in enumerate(family):
        while m:
            low = m & -m
            inset[low.bit_length() - 1] |= 1 << k
            m ^= low
    full = (1 << K) - 1
    A = [full & ~(inset[p] | inset[q]) for p, q in EDGES]
    checked = 0
    for e0 in anchors:
        rest = [e for e in range(len(EDGES)) if e != e0]
        for i1, e1 in enumerate(rest):
            P1 = A[e0] & A[e1]
            for i2 in range(i1 + 1, len(rest)):
                P2 = P1 & A[rest[i2]]
                for e3 in rest[i2 + 1:]:
                    if not P2 & A[e3]:
                        return checked, (e0, e1, rest[i2], e3)
                checked += len(rest) - i2 - 1
    return checked, None


def endpoint_mask(F):
    """Bitmask of V(F); bitwise OR, because edges of F may share endpoints."""
    VF = 0
    for e in F:
        p, q = EDGES[e]
        VF |= (1 << p) | (1 << q)
    return VF


def random_check(family, trials, rng):
    for _ in range(trials):
        F = rng.sample(range(len(EDGES)), 4)
        VF = endpoint_mask(F)
        if not any(not m & VF for m in family):
            return F
    return None


def witness_text(col):
    """SPEC-format hypergraph: one hyperedge per vertex of G; coordinate c = index of its colour-c edge."""
    eid = {e: i for i, e in enumerate(EDGES)}
    edges = []
    for p in range(98):
        inc = {col[(min(p, q), max(p, q))]: eid[(min(p, q), max(p, q))] for q in ADJ[p]}
        edges.append([inc[c] for c in range(5)])
    text = json.dumps({"claim": "lovasz-reduction", "r": 5, "edges": edges,
                       "note": "line hypergraph of torus7; regenerate with check_torus7.py --write-witness"},
                      separators=(",", ":"))
    return text + "\n"


def selftest(group, anchors, family, seeds):
    say("self-test: negative controls")
    rng = random.Random(7)
    # 1. a certificate with only one seed must be rejected
    _, bad = deletion_check(load_family(seeds[:1], group), anchors)
    assert bad is not None, "control failed: one-seed certificate was accepted"
    say(f"  one-seed certificate -> uncovered F found, as required: {[(V[EDGES[e][0]], V[EDGES[e][1]]) for e in bad]}")
    # 2. a family of sets that all contain vertex 0 cannot avoid an edge at vertex 0
    _, bad = deletion_check([m for m in family if m & 1], anchors)
    assert bad is not None, "control failed: vertex-0 family accepted"
    say("  family of sets through one vertex -> rejected, as required")
    # 3. a non-independent seed must be rejected
    broken = [list(v) for v in seeds[0]]
    broken[1] = list(V[ADJ[vid(*broken[0])][1]])          # a neighbour of the first vertex
    try:
        load_family([broken], group)
        raise SystemExit("control failed: non-independent seed accepted")
    except AssertionError:
        say("  non-independent seed -> rejected, as required")
    # 4. the alpha enumeration is not vacuous: asked to rule out 33, it must find one
    try:
        alpha_upper(33)
        raise SystemExit("control failed: alpha enumeration did not find a 33-set")
    except LargeIndependentSet as exc:
        say(f"  alpha enumeration asked to exclude 33 -> finds one, as required ({str(exc)[:45]}...)")
    # 5. the exact grid DP (the heart of step 3) agrees with brute force on random small cases
    for _ in range(300):
        rows = tuple(rng.getrandbits(7) & rng.getrandbits(7) for _ in range(7))
        cells = [(u, v) for v in range(7) for u in range(7) if (rows[v] >> u) & 1]
        if len(cells) > 18:
            continue
        nbr = lambda a, b: (a[1] == b[1] and (a[0] - b[0]) % 7 in (1, 6)) or (a[0] == b[0] and (a[1] - b[1]) % 7 in (1, 6))
        best = 0
        for k in range(len(cells), 0, -1):
            if any(all(not nbr(a, b) for a, b in itertools.combinations(c, 2)) for c in itertools.combinations(cells, k)):
                best = k
                break
        assert grid_alpha_exact(rows) == best, ("grid DP disagrees with brute force", rows)
    assert grid_alpha_exact((127,) * 7) == 21
    say("  grid DP == brute force on random free-cell sets; alpha(C7 x C7) = 21")
    # 6. endpoint masks of edge sets with shared endpoints (regression test)
    star0 = [EDGES.index((min(0, q), max(0, q))) for q in ADJ[0][:4]]
    assert popcount(endpoint_mask(star0)) == 5, "endpoint mask wrong for edges sharing a vertex"
    say("  endpoint mask of 4 edges at one vertex has 5 vertices, as required")


def main():
    if not __debug__:
        sys.exit("refusing to run under python -O: the checks use assert")
    args = sys.argv[1:]
    col = check_basic()
    say("G: 98 vertices, 245 edges, simple, 5-regular; proper 5-edge-colouring checked")
    wbytes = witness_text(col).encode("ascii")
    wsha = hashlib.sha256(wbytes).hexdigest()
    if "--write-witness" in args:
        out = args[args.index("--write-witness") + 1]
        Path(out).write_bytes(wbytes)          # bytes: no newline translation on any OS
        say(f"wrote {out}, sha256 {wsha}")
    shipped = Path(__file__).with_name("torus7-hypergraph.json")
    if not shipped.exists():
        say(f"note: {shipped.name} not found next to the checker; skipping the byte comparison")
    else:
        got = shipped.read_bytes().replace(b"\r\n", b"\n")   # tolerate CRLF from a Windows checkout
        if got != wbytes:
            sys.exit(f"FAIL: {shipped.name} differs from the hypergraph built here (expected sha256 {wsha})")
        say(f"{shipped.name} is exactly the hypergraph built from the description (sha256 {wsha[:16]}... with LF endings)")
    group, anchors = build_group()
    say(f"784 automorphisms checked; vertex-transitive; {len(anchors)} edge orbits")

    patterns, dp_calls = alpha_upper()
    say(f"alpha(G) <= 33: {patterns} layer-0 patterns enumerated, {dp_calls} exact layer-1 DPs, none reaches 34")

    positional = [a for i, a in enumerate(args) if not a.startswith("--") and (i == 0 or args[i - 1] != "--write-witness")]
    cert = Path(positional[0]) if positional else Path(__file__).with_name("torus7-seeds.json")
    raw = cert.read_bytes()
    seeds = json.loads(raw)["seeds"]
    family = load_family(seeds, group)
    say(f"alpha(G) >= 33; certificate {cert.name} (sha256 {hashlib.sha256(raw).hexdigest()[:16]}...): "
        f"{len(seeds)} seeds -> {len(family)} independent 33-sets, all checked")

    checked, bad = deletion_check(family, anchors)
    if bad:
        sys.exit(f"FAIL: no certificate set avoids F = {[(V[EDGES[e][0]], V[EDGES[e][1]]) for e in bad]}")
    say(f"all {checked} anchored 4-edge sets F keep alpha = 33 (covers all C(245,4) = 146,475,945 by symmetry)")
    bad = random_check(family, 20000, random.Random(2026))
    if bad:
        sys.exit(f"FAIL: random F = {[EDGES[e] for e in bad]} not covered (symmetry argument broken?)")
    say("20,000 random 4-edge sets checked directly, without symmetry: all keep alpha = 33")

    if "--selftest" in args:
        selftest(group, anchors, family, seeds)
    print("VERIFIED: the line hypergraph of G is 5-partite and 5-uniform with nu = 33, and deleting "
          "any 4 of its vertices leaves nu = 33. Lovasz's conjecture fails at r = 5.")


if __name__ == "__main__":
    main()
