"""Shared Python model of the Lean grid computation (Lovasz5/GridCompute.lean).

Everything here mirrors the Lean definitions exactly, so that the hint streams
produced by gen_grid.py are accepted by the kernel. The hints are untrusted:
Lean re-checks every bound.

Conventions:
  A-grid (layer 0): cell (x, y), row mask a_x has bit y.
  B-grid (layer 1): cell (u, v) is the G-vertex (psi(u, v), layer 1).
  psi(x, y) = (2(x + y) mod 7, 2(x - y) mod 7), an involution.
  A-cell (x, y) and B-cell psi(x, y) are joined by a rung.
  occR: 49-bit word, bit 7v + u set when B-cell (u, v) is blocked by A.
  occC: 49-bit word, bit 7u + v set when B-cell (u, v) is blocked by A.
"""


def rot7(s):
    return ((s << 1) | (s >> 6)) & 127


def is_ind(s):
    return s & rot7(s) == 0


IND7 = [s for s in range(128) if is_ind(s)]
OPTS = [[s for s in IND7 if s & f == s] for f in range(128)]
PC = [bin(s).count("1") for s in range(128)]
ROWMAX = [max(PC[s] for s in OPTS[f]) for f in range(128)]
A0 = 0b0010101  # row 0 of A is {0, 2, 4}


def psi(x, y):
    return (2 * (x + y)) % 7, (2 * (x - y)) % 7


def T(x, s):
    out = 0
    for y in range(7):
        if (s >> y) & 1:
            u, v = psi(x, y)
            out |= 1 << (7 * v + u)
    return out


def TC(x, s):
    out = 0
    for y in range(7):
        if (s >> y) & 1:
            u, v = psi(x, y)
            out |= 1 << (7 * u + v)
    return out


def free_of(occ, v):
    return 127 ^ ((occ >> (7 * v)) % 128)


# ---------------------------------------------------------------- path bound
def path_b(h, m, fs, cost=None):
    """Lean `pathB`: base-3 digits of h choose isolate (0), branch-cut (1), branch-mask (2)."""
    if cost is not None:
        cost[0] += 1
    if not fs:
        return 0
    if len(fs) == 1:
        return ROWMAX[fs[0] & m]
    f0, f1, rest = fs[0], fs[1], fs[2:]
    d = h % 3
    if d == 0:
        return ROWMAX[f0 & m] + path_b(h // 3, 127, fs[1:], cost)
    if d == 1:
        best = 0
        for s in OPTS[f1]:
            if cost is not None:
                cost[0] += 1
            best = max(best, PC[s] + ROWMAX[f0 & m & (127 ^ s)])
        return best + path_b(h // 3, 127, rest, cost)
    best = 0
    for s in OPTS[f1]:
        if cost is not None:
            cost[0] += 1
        best = max(best, PC[s] + ROWMAX[f0 & m & (127 ^ s)] + path_b(h // 3, 127 ^ s, rest, cost))
    return best


def leaf_rows(occR, occC, h):
    occ = occR if h % 2 == 0 else occC
    k = (h // 2) % 7
    d = 1 if (h // 14) % 2 == 0 else 6
    return [free_of(occ, (k + d * i) % 7) for i in range(7)]


def leaf_ok(occR, occC, need, h):
    return path_b(h // 28, 127, leaf_rows(occR, occC, h)) < need


def digits_of_composition(comp):
    """composition of 7 into blocks -> base-3 digit number for path_b."""
    digs = []
    for L in comp:
        if L == 1:
            digs.append(0)
        else:
            # branch-mask while at least 3 rows remain in the block, then cut or isolate
            rem = L
            while rem >= 4:
                digs.append(2)
                rem -= 2
            if rem == 3:
                digs += [2, 0]
            elif rem == 2:
                digs.append(1)
    n = 0
    for dgt in reversed(digs):
        n = 3 * n + dgt
    return n


def compositions(n):
    if n == 0:
        yield ()
        return
    for p in range(1, n + 1):
        for rest in compositions(n - p):
            yield (p,) + rest


COMPS = [(c, digits_of_composition(c)) for c in compositions(7)]


def best_hint(occR, occC, need):
    """cheapest hint closing the leaf; returns (hint, cost) or None."""
    best = None
    for o in (0, 1):
        for k in range(7):
            for d in (0, 1):
                rows = leaf_rows(occR, occC, o + 2 * k + 14 * d)
                for comp, dg in COMPS:
                    cost = [0]
                    if path_b(dg, 127, rows, cost) < need and (best is None or cost[0] < best[1]):
                        best = (o + 2 * k + 14 * d + 28 * dg, cost[0])
                if best is not None and best[1] <= 8:
                    return best
    return best
