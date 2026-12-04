import Lovasz5.Witness
import Lovasz5.GridSound

/-!
# Fact 1: `ν(H) ≤ 33`

The hyperedges are indexed by the vertices of a graph `G`: hyperedge `7x + y` is the A-cell
`(x, y)` (layer 0), and hyperedge `49 + 7X + Y` is the B-cell `(u, v)` with `(X, Y) = ψ(u, v)`
(layer 1). Hyperedges of neighbouring cells meet, as checked below from the data, so a matching
gives an admissible pair of grids, and `Grid.grid_bound_of` bounds it.
-/

namespace Lovasz5

open Grid

/-- The hyperedge of the A-cell `(x, y)`. -/
def cellA (x y : Fin 7) : Fin 98 := ⟨7 * x.val + y.val, by omega⟩

/-- The hyperedge of the B-cell `(u, v)`. -/
def cellB (u v : Fin 7) : Fin 98 :=
  ⟨49 + 7 * (psi u v).1.val + (psi u v).2.val, by have := (psi u v).1.isLt; omega⟩

/-- Hyperedges `v` and `w` share a label, and some label of `v` is not in `w`. -/
def meetsB (v w : Nat) : Bool :=
  ((List.range 5).any fun i => (List.range 5).any fun j => ePk v i == ePk w j) &&
    ((List.range 5).any fun i => (List.range 5).all fun j => ePk v i != ePk w j)

theorem meets_A1 : ∀ x y : Fin 7, meetsB (cellA x y) (cellA (x + 1) y) = true := by
  decide +kernel
theorem meets_A2 : ∀ x y : Fin 7, meetsB (cellA x y) (cellA x (y + 1)) = true := by
  decide +kernel
theorem meets_B1 : ∀ u v : Fin 7, meetsB (cellB u v) (cellB (u + 1) v) = true := by
  decide +kernel
theorem meets_B2 : ∀ u v : Fin 7, meetsB (cellB u v) (cellB u (v + 1)) = true := by
  decide +kernel
theorem meets_R : ∀ x y : Fin 7, meetsB (cellA x y) (cellB (psi x y).1 (psi x y).2) = true := by
  decide +kernel

/-- Two meeting hyperedges cannot both lie in a matching. -/
theorem not_both {M : Finset (Finset (Fin 245))} (hM : IsMatching M) {v w : Fin 98}
    (hmeet : meetsB v w = true) (hv : star v ∈ M) (hw : star w ∈ M) : False := by
  simp only [meetsB, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, bne_iff_ne, ne_eq] at hmeet
  obtain ⟨⟨i, hi, j, hj, hij⟩, ⟨k, hk, hk'⟩⟩ := hmeet
  have hne : star v ≠ star w := by
    intro heq
    have : E v ⟨k, hk⟩ ∈ star w := heq ▸ E_mem_star v ⟨k, hk⟩
    obtain ⟨j', hj'⟩ := mem_star.1 this
    apply hk' j' j'.isLt
    have h1 := E_val_eq v ⟨k, hk⟩
    have h2 := E_val_eq w j'
    rw [hj'] at h2
    simp only at h1
    omega
  have hdisj : Disjoint (star v) (star w) := hM hv hw hne
  have h1 : E v ⟨i, hi⟩ ∈ star w := by
    have : E v ⟨i, hi⟩ = E w ⟨j, hj⟩ := by
      apply Fin.ext
      have h1 := E_val_eq v ⟨i, hi⟩
      have h2 := E_val_eq w ⟨j, hj⟩
      simp only at h1 h2
      omega
    rw [this]; exact E_mem_star w _
  exact Finset.disjoint_left.1 hdisj (E_mem_star v _) h1

theorem cells_bijective : Function.Bijective
    (Sum.elim (fun p : Fin 7 × Fin 7 => cellA p.1 p.2) (fun p : Fin 7 × Fin 7 => cellB p.1 p.2)) := by
  decide +kernel

/-- **Fact 1**, given the finite enumeration: every matching of the witness has at most 33 edges. -/
theorem matching_le_33 (hall : AllChunks) {M : Finset (Finset (Fin 245))}
    (hME : M ⊆ torusH.edges) (hM : IsMatching M) : M.card ≤ 33 := by
  classical
  set A : Cells := fun x y => decide (star (cellA x y) ∈ M)
  set B : Cells := fun u v => decide (star (cellB u v) ∈ M)
  have key : ∀ {v w : Fin 98}, meetsB v w = true → star v ∈ M → star w ∉ M :=
    fun hm hv hw => not_both hM hm hv hw
  have hA : IndepT A := by
    intro x y h
    simp only [A, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    exact ⟨key (meets_A1 x y) h, key (meets_A2 x y) h⟩
  have hB : IndepT B := by
    intro u v h
    simp only [B, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    exact ⟨key (meets_B1 u v) h, key (meets_B2 u v) h⟩
  have hAB : Rung A B := by
    intro x y h
    simp only [A, B, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    exact key (meets_R x y) h
  have hbound := grid_bound_of hall hA hB hAB
  -- |M| ≤ #{v | star v ∈ M} = |A| + |B|
  have hsub : M ⊆ (Finset.univ.filter fun v => star v ∈ M).image star := by
    intro e he
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (hME he)
    exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hcard : (Finset.univ.filter fun v => star v ∈ M).card = gcard A + gcard B := by
    rw [Finset.card_filter]
    rw [← cells_bijective.sum_comp (fun v => if star v ∈ M then 1 else 0),
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, gcard, A, B]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_ <;>
      split_ifs with h <;> simp [h]
  calc M.card ≤ ((Finset.univ.filter fun v => star v ∈ M).image star).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun v => star v ∈ M).card := Finset.card_image_le
    _ ≤ 33 := hcard ▸ hbound

theorem nu_le_33 (hall : AllChunks) : matchingNumber torusH.edges ≤ 33 :=
  matchingNumber_le fun _ hME hM => matching_le_33 hall hME hM

end Lovasz5
