# A 5-partite counterexample to Lovász's 1975 conjecture

**Conjecture (Lovász, 1975).** Every r-partite r-uniform hypergraph H with
at least one edge has a set of at most r − 1 vertices whose deletion lowers
its matching number ν(H). The modern statement is Conjecture 1.2 in
Clow–Haxell–Mohar, arXiv:2505.05339, and Ryser's conjecture would follow
from it. It is already known to fail at:
- r = 3 (CHM; Abiad–Garbe–Povill–Spiegel, arXiv:2506.21286);
- r = 4 (AGPS).

**Claim.** It fails at r = 5.

**What this does not refute.** CHM also propose a weaker form (their
Conjecture 4.3): for some 1 ≤ k ≤ r − 1, deleting some k(r − 1) vertices
lowers ν by at least k. Our example **satisfies** it, with k = 2. Proof:
- take two non-adjacent vertices t1, t2 of G with two common neighbours
  (a 4-cycle), and let X = N[t1] ∪ N[t2], which has 10 vertices;
- any independent set of G − X extends by t1 and t2, so
  α(G − X) ≤ α(G) − 2;
- 8 edges cover X: a maximum matching of G[X] (2 edges) plus one edge at
  each of the 6 other vertices.

So deleting those 8 hypergraph vertices lowers ν by at least 2. (Found by
the blind reviewer.)

## The example

Let G have the 98 vertices (x, y, j) with x, y ∈ Z/7 and j ∈ {0, 1}. Its
edges are:

- (x, y, 0) ~ (x, y, 1);
- in layer 0, the steps ±(1, 0) and ±(0, 1);
- in layer 1, the steps ±(2, 2) and ±(2, −2).

G is 5-regular and has a proper 5-edge-colouring (explicit in the checker).
Take H to be its line hypergraph:
- the vertices of H are the edges of G, split into 5 parts by colour;
- each vertex of G gives one hyperedge, made of its 5 incident edges.

Then:
- a matching of H is an independent set of G, so ν(H) = α(G) = 33;
- deleting 4 vertices of H means deleting the endpoints of 4 edges of G;
- **for every set F of 4 edges, α(G − V(F)) = 33.**

So no set of at most 4 vertices of H lowers ν(H).

H has 98 hyperedges on 245 vertices, 49 in each part, and τ(H) = 49.

## Check it yourself

```sh
python3 check_torus7.py              # standard library only, Python 3.8+; about 40-70 s
python3 check_torus7.py --selftest   # also runs negative controls (+2 s)
```

`--selftest` checks that the checker can fail. It must reject:
- a one-seed certificate;
- a family that cannot avoid some edge;
- a non-independent seed.
It must also find a 33-set when asked to rule one out, and its dynamic
programme must agree with brute force on random cases.

Files:
- `check_torus7.py`: the checker. Its docstring gives the complete
  argument.
- `torus7-seeds.json`: the certificate. It holds 92 independent 33-sets;
  their images under the graph's symmetries cover every 4-edge deletion.
  The checker re-checks every set, so a wrong certificate can only make it
  fail.
- `torus7-hypergraph.json`: the hypergraph itself, as a list of 98
  five-tuples (sha256 `9c84ba93…fc4f3c3b`).
  - The checker rebuilds it from the description and requires the file to
    match byte for byte. `--write-witness` regenerates it.
  - Line endings don't matter: the checker accepts CRLF copies.

### Why α(G) ≥ 33: an explicit independent set

Take I = {(x, y, j) : y ∈ Y_j(x)}, with the sets below. It has 15 points
in layer 0 and 18 in layer 1, 33 in all. You can check by hand that no two
are adjacent. (This set comes from an independent outside review.)

| x | Y_0(x) (layer 0) | Y_1(x) (layer 1) |
|---:|:---|:---|
| 0 | {2, 5} | {1, 4} |
| 1 | {0, 3} | {1, 2, 4, 5, 6} |
| 2 | {1, 4, 6} | {5} |
| 3 | {2, 5} | ∅ |
| 4 | {0, 3} | {1, 2, 4, 5, 6} |
| 5 | {2} | {0, 1, 4, 5} |
| 6 | {1, 4, 6} | {5} |

### Why α(G) ≤ 33

We know no short human proof. Averaging over local windows gives only
α ≤ 36, and the Hoffman bound gives 42. The check is a small exhaustive
argument:

1. Suppose I is independent with |I| = 34. Swapping the layers is an
   automorphism, so we may assume at least 17 points of I lie in layer 0.
2. Layer 0 is a 7 × 7 torus grid. Each row is a 7-cycle and holds at most
   3 points, so some row holds exactly 3. The independent triples of a
   7-cycle are the rotations of {0, 2, 4}, so by translation that row is
   row 0 with points {0, 2, 4}.
3. Enumerate every such layer-0 pattern with at least 17 points.
4. For each pattern, layer 1 is again a 7 × 7 torus grid, in the
   coordinates u = 2(x + y), v = 2(x − y), with the cells used in layer 0
   removed (because of the rungs). An exact row-by-row dynamic programme
   shows the two layers never total 34.

### Why every 4-edge deletion keeps α = 33

G has 784 automorphisms, all verified. Up to symmetry, every set F of 4
edges contains one of 2 representative edges. For each of the 7.2 million
such F, the checker finds a certificate set that avoids all endpoints of
F. As a symmetry-free cross-check, it also tests 20,000 random F directly.

## How it was found and checked

- **Found by** an AI search, GPT-6.2 Astra via Codex, over Cayley graphs of
  all groups of even order up to 120. As a Cayley graph, G is on
  C7 × D14.
- **Checked by:**
  - two verifiers written blind to each other by different model families
    (Claude Opus and GPT-6.2 Astra), working on the raw hypergraph;
  - an independent rebuild and SAT check;
  - this standalone checker, whose α enumeration finds the same 86,710
    layer-0 patterns as an independent derivation of the argument;
  - a blind adversarial review by a separate Claude Opus agent. It was not
    shown the search code or the verifiers, and its verdict is CONFIRMED;
    it wrote two checkers of its own (Python, and C enumerating all 146 M
    sets without symmetry).
- **The exact file `torus7-hypergraph.json`:** both blind verifiers return
  VIOLATED with ν = 33.
- **Lean:** not yet formalised.

A second, unrelated example exists: a 132-vertex arc-transitive coset graph
of PSL(2,11), with ν = 45.

## Common objections

**"G cannot be 5-edge-coloured, because each layer has an odd number (49)
of vertices."** Each colour class must be a perfect matching. Since each
layer is odd, every class must contain an **odd number of rungs** (the
cross-layer edges), not zero. The rungs need not share a colour. In the
explicit colouring, the classes have 49 edges each, the rungs split
7 / 7 / 7 / 7 / 21, and every vertex sees each colour exactly once. Step 1
of the checker asserts this.

**"Deleting a vertex of L(G) means deleting an edge of G, not its
endpoints."** In the conjecture, deleting a hypergraph vertex deletes every
hyperedge through it (CHM's H − S). The hypergraph vertex uv lies in
exactly the hyperedges of u and of v, so deleting it removes both. That is
the same as deleting u and v from G. AGPS use the same reduction (Lemma 7).
Merely shrinking hyperedges can never lower ν, so that reading would make
the conjecture trivially false.
