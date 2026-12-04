/-!
# Assembling many certificate theorems into one `∀ x ∈ l` statement
-/

namespace Lovasz5

theorem forall_mem_nil' {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => absurd h List.not_mem_nil

theorem forall_mem_cons' {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a)
    (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ha
  · exact hl x hx

end Lovasz5
