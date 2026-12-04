import Lovasz5.Fact1
import Lovasz5.Fact2
import Lovasz5.CoverAll
import Lovasz5.GridAll

/-!
# Lovász's conjecture fails for `r = 5`

`torusH` (the witness `public/torus7-hypergraph.json`) is a 5-partite 5-uniform hypergraph with
`ν = 33` in which deleting any set of at most 4 vertices leaves `ν = 33`.
-/

namespace Lovasz5

/-- **Fact 1.** `ν(H) ≤ 33`. -/
theorem fact1 : matchingNumber torusH.edges ≤ 33 := nu_le_33 Grid.allChunks

/-- **Fact 2.** For every `S` with `|S| ≤ 4`, `ν(H - S) ≥ 33`. -/
theorem fact2 (S : Finset (Fin 245)) (hS : S.card ≤ 4) :
    33 ≤ matchingNumber (deleteVertices torusH.edges S) :=
  nu_delete_ge (good_of_card_le_four Cover.covers0 Cover.covers4 hS)

/-- **Lovász's conjecture (CHM, arXiv:2505.05339, Conjecture 1.2) is false for `r = 5`.** -/
theorem lovasz_conjecture_false_r5 : ¬ LovaszConjecture 5 := by
  intro h
  obtain ⟨S, hS, hlt⟩ := h (Fin 245) torusH
    ⟨star 0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
  have h1 := fact1
  have h2 := fact2 S hS
  omega

end Lovasz5

#print axioms Lovasz5.lovasz_conjecture_false_r5
