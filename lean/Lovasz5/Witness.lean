import Lovasz5.Statement
import Lovasz5.HyperData

/-!
# The witness: a 5-partite 5-uniform hypergraph on 245 vertices with 98 edges

The data is `public/torus7-hypergraph.json`, copied verbatim into `HyperData.lean`.
Vertices are the labels `0, ..., 244` (as `Fin 245`); hyperedge `v` (`v : Fin 98`) is the set of
the five labels in entry `v` of the JSON `edges` list; the part of a label is the position at
which it occurs.
-/

namespace Lovasz5

/-- Entry `i` of hyperedge `v`. -/
def E (v : Fin 98) (i : Fin 5) : Fin 245 := Fin.ofNat 245 ((hyperedgeData.getD v []).getD i 0)

/-- Hyperedge `v`: the set of its five labels. -/
def star (v : Fin 98) : Finset (Fin 245) := Finset.univ.image (E v)

/-- The part of a label. -/
def part (e : Fin 245) : Fin 5 := Fin.ofNat 5 (partData.getD e 0)

/-- The data really is a list of 98 lists of 5 labels, each label `< 245`. -/
theorem hyperedgeData_shape :
    hyperedgeData.length = 98 ∧ ∀ l ∈ hyperedgeData, l.length = 5 ∧ ∀ n ∈ l, n < 245 := by
  decide +kernel

/-- Entry `i` of every hyperedge lies in part `i`. -/
theorem part_E : ∀ v : Fin 98, ∀ i : Fin 5, part (E v i) = i := by decide +kernel

theorem mem_star {v : Fin 98} {e : Fin 245} : e ∈ star v ↔ ∃ i, E v i = e := by
  simp [star]

theorem E_mem_star (v : Fin 98) (i : Fin 5) : E v i ∈ star v := mem_star.2 ⟨i, rfl⟩

theorem star_nonempty (v : Fin 98) : (star v).Nonempty := ⟨_, E_mem_star v 0⟩

/-- **The witness hypergraph.** -/
def torusH : PartiteHypergraph 5 (Fin 245) where
  part := part
  edges := Finset.univ.image star
  one_per_part := by
    intro e he i
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 he
    refine ⟨E v i, ⟨E_mem_star v i, part_E v i⟩, ?_⟩
    rintro w ⟨hw, hpw⟩
    obtain ⟨j, rfl⟩ := mem_star.1 hw
    rw [part_E] at hpw
    rw [hpw]

theorem torusH_edges : torusH.edges = Finset.univ.image star := rfl

/-! ### Packed versions of the data, for kernel computation -/

/-- Entry `i` of hyperedge `v`, read from the packed table. -/
def ePk (v i : Nat) : Nat := (eData >>> (8 * (5 * v + i))) % 256

theorem E_val_eq : ∀ v : Fin 98, ∀ i : Fin 5, (E v i).val = ePk v i := by decide +kernel

/-- The labels of hyperedge `v` as a 245-bit mask, read from the packed table. -/
def inc (v : Nat) : Nat := (incData >>> (245 * v)) % 2 ^ 245

theorem inc_eq : ∀ v : Fin 98,
    inc v = 2 ^ ePk v 0 ||| 2 ^ ePk v 1 ||| 2 ^ ePk v 2 ||| 2 ^ ePk v 3 ||| 2 ^ ePk v 4 := by
  decide +kernel

theorem testBit_inc (v : Fin 98) (e : Nat) :
    (inc v).testBit e = true ↔ ∃ i, (E v i).val = e := by
  rw [inc_eq v]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, E_val_eq]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]
  · rintro ⟨i, h⟩
    fin_cases i <;> simp_all

theorem testBit_inc_iff_mem (v : Fin 98) (e : Fin 245) :
    (inc v).testBit e = true ↔ e ∈ star v := by
  rw [testBit_inc, mem_star]
  exact exists_congr fun i => Fin.val_inj

end Lovasz5
