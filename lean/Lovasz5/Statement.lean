import Mathlib

/-!
# Lovász's matching-reduction conjecture (1975)

Source: L. Lovász, Mat. Lapok 26 (1975), 209–264, pp. 230–231; modern statement
Clow–Haxell–Mohar, arXiv:2505.05339, **Conjecture 1.2**:

> Let `r ≥ 2` and let `H` be an `r`-partite `r`-uniform hypergraph with at least one edge.
> Then there is a set `S` of at most `r - 1` vertices with `ν(H - S) < ν(H)`.

Here `H - S` deletes the vertices of `S` together with every edge that meets `S`, and `ν` is the
matching number (the largest number of pairwise disjoint edges).

This file only contains definitions; it is meant to be audited on its own.
The proof that the conjecture fails for `r = 5` is `Lovasz5.lovasz_conjecture_false_r5`
(file `Lovasz5/Main.lean`).
-/

namespace Lovasz5

/-- An `r`-partite `r`-uniform hypergraph on the vertex type `V`: every vertex lies in one of
`r` parts, and every edge has exactly one vertex in each part. -/
structure PartiteHypergraph (r : ℕ) (V : Type) [DecidableEq V] where
  /-- the part of each vertex -/
  part : V → Fin r
  /-- the edges, as sets of vertices -/
  edges : Finset (Finset V)
  /-- every edge has exactly one vertex in each part -/
  one_per_part : ∀ e ∈ edges, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i

variable {V : Type}

/-- A matching is a set of pairwise disjoint edges. -/
def IsMatching (M : Finset (Finset V)) : Prop :=
  (M : Set (Finset V)).PairwiseDisjoint id

open Classical in
/-- `ν(E)`: the largest size of a matching contained in `E`. -/
noncomputable def matchingNumber (E : Finset (Finset V)) : ℕ :=
  (E.powerset.filter IsMatching).sup Finset.card

/-- `H - S`: delete the vertices in `S`, together with every edge through them. -/
def deleteVertices [DecidableEq V] (E : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  E.filter (fun e => Disjoint e S)

/-- **Lovász's conjecture** for a given `r` (CHM, arXiv:2505.05339, Conjecture 1.2). -/
def LovaszConjecture (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : PartiteHypergraph r V),
    H.edges.Nonempty → ∃ S : Finset V, S.card ≤ r - 1 ∧
      matchingNumber (deleteVertices H.edges S) < matchingNumber H.edges

/-! ### Basic facts about `matchingNumber` -/

theorem card_le_matchingNumber {E M : Finset (Finset V)} (hME : M ⊆ E) (hM : IsMatching M) :
    M.card ≤ matchingNumber E := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hME, hM⟩)

theorem matchingNumber_le {E : Finset (Finset V)} {k : ℕ}
    (h : ∀ M ⊆ E, IsMatching M → M.card ≤ k) : matchingNumber E ≤ k := by
  classical
  unfold matchingNumber
  refine Finset.sup_le fun M hM => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact h M hM.1 hM.2

/-! ### Sanity checks: the definitions are not vacuous -/

/-- A single edge has matching number 1. -/
theorem matchingNumber_singleton (e : Finset V) : matchingNumber ({e} : Finset (Finset V)) = 1 := by
  apply le_antisymm
  · apply matchingNumber_le
    intro M hM _
    exact (Finset.card_le_card hM).trans (by simp)
  · have : IsMatching ({e} : Finset (Finset V)) := by
      simp [IsMatching]
    simpa using card_le_matchingNumber (subset_refl _) this

/-- Deleting a vertex of that edge lowers the matching number to 0. -/
theorem matchingNumber_delete_singleton [DecidableEq V] {e : Finset V} {v : V} (hv : v ∈ e) :
    matchingNumber (deleteVertices ({e} : Finset (Finset V)) {v}) = 0 := by
  have : deleteVertices ({e} : Finset (Finset V)) {v} = ∅ := by
    ext f
    simp only [deleteVertices, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl
    simpa [Finset.disjoint_singleton_right] using hv
  rw [this]
  apply Nat.eq_zero_of_le_zero
  apply matchingNumber_le
  intro M hM _
  simp [Finset.subset_empty.1 hM]

end Lovasz5
