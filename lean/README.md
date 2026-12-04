# Lean proof: Lovász's conjecture fails at r = 5

```lean
theorem Lovasz5.lovasz_conjecture_false_r5 : ¬ Lovasz5.LovaszConjecture 5
-- 'Lovasz5.lovasz_conjecture_false_r5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof uses Lean 4.29.1 and Mathlib v4.29.1. It contains no `sorry`
and no `native_decide`. Every finite check runs by `decide +kernel`, which
is evaluated by the Lean kernel itself.

## What to read

1. `Lovasz5/Statement.lean` holds the definitions: `PartiteHypergraph`,
   `IsMatching`, `matchingNumber`, `deleteVertices` and `LovaszConjecture`.
   They follow Clow–Haxell–Mohar, arXiv:2505.05339, Conjecture 1.2. The
   file also has two sanity lemmas showing the definitions are not vacuous.
2. `Lovasz5/Witness.lean` and `Lovasz5/HyperData.lean` build the witness
   `torusH`. Its hyperedges are the `edges` list of
   `../torus7-hypergraph.json`, copied verbatim; the sha256 is in the
   header.
3. `Lovasz5/Main.lean` proves the theorem from two facts:
   - `fact1 : ν(H) ≤ 33`;
   - `fact2 : |S| ≤ 4 → 33 ≤ ν(H − S)`.

## How the proof is organised

| File | Role |
|---|---|
| `Fact1.lean`, `GridCompute.lean`, `GridSpec.lean`, `GridSound.lean` | ν ≤ 33. The layer swap and translations reduce it to 86,710 layer-0 patterns; a kernel-evaluated enumeration closes each leaf with a hinted bound. |
| `GridCert/G*.lean`, `GridAll.lean`, `GridData.lean` | the 215 enumeration chunks with their hint streams, and packed tables (generated) |
| `Fact2.lean`, `AutData.lean` | 5 generating automorphisms (checked) reduce every deletion set to two anchor edges plus stabiliser representatives |
| `CoverCompute.lean`, `CoverSound.lean`, `CoverCert/C*.lean`, `CoverAll.lean` | 96 covering certificates over 7,017 independent 33-sets (generated), and their soundness |

The generated files are untrusted certificate data. The kernel re-checks
every claim in them, and the soundness lemmas hold for any certificate.
`dev/NegControls.lean` shows that the kernel rejects:
- a corrupted hint;
- a cover with one member dropped;
- a member that is not a matching.

## Build

You need `elan`, with the toolchain picked up from `lean-toolchain`. From
this directory:

```sh
lake exe cache get        # prebuilt Mathlib
ulimit -s unlimited       # the kernel checks recurse deeply
LEAN_NUM_THREADS=8 lake build
```

**Resources:** a clean build of this project, on top of the cached Mathlib,
takes about 2.5 min with 8 parallel jobs, about 19 CPU-minutes in all.

**Memory:** each certificate file needs up to about 7 GB of RAM. With 8
jobs the total peaks near 26-40 GB, so lower the parallelism on smaller
machines. To limit the job count, run `lake build -j 2`, or pin the
process to fewer cores (for example with `taskset`).

To print the axioms:

```sh
echo 'import Lovasz5
#print axioms Lovasz5.lovasz_conjecture_false_r5' > Axioms.lean
lake env lean Axioms.lean
```

## Regenerating the certificates

This needs Python 3 and NumPy:

```sh
cd gen
python gen_grid_data.py   # GridData.lean (tables)
python gen_grid.py        # GridCert/*.lean, GridAll.lean (about 12 min on 8 cores)
python gen_cover.py       # HyperData.lean, AutData.lean, CoverCert/*.lean, CoverAll.lean (about 1 min)
```

`gen_cover.py` reproduces the shipped files byte for byte.

## Credits

The proof was written by a Claude Opus agent and checked by a separate
Claude session. That session audited the statement and the witness data,
scanned the sources for escape hatches, and rebuilt the project from
scratch.
