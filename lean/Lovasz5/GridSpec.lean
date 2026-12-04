import Lovasz5.GridCompute

/-!
# Properties of the lookup tables, checked by kernel evaluation

Each statement is a finite check over small numbers, proved by `decide +kernel`.
-/

namespace Lovasz5.Grid

/-- The 29 independent sets of the 7-cycle (as 7-bit masks). -/
def ind7List : List Nat :=
  [0, 1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21, 32, 33, 34, 36, 37, 40, 41, 42, 64, 66, 68, 72,
   74, 80, 82, 84]

theorem isInd_mem : ∀ s < 128, isInd s = true → s ∈ ind7List := by decide +kernel

theorem opts_complete : ∀ f < 128, ∀ s ∈ ind7List, s &&& f = s → s ∈ optsList f := by
  decide +kernel

theorem rowmax_spec : ∀ f < 128, ∀ s ∈ ind7List, s &&& f = s → pc7 s ≤ rowmax f := by
  decide +kernel

theorem pc7_le_three : ∀ s ∈ ind7List, pc7 s ≤ 3 := by decide +kernel

theorem pc7_a0 : pc7 a0 = 3 := by decide +kernel

/-! The blocked-cell tables: bit `7v + u` of `tr x s` is set exactly when `(x, y) = ψ(u, v)`
for some `y ∈ s`, where `ψ(u, v) = (2(u + v), 2(u - v)) mod 7`; `tc` is the transposed layout. -/

theorem tr_spec0 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tr 0 s).testBit (7 * v + u) = true →
    0 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tr_spec1 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tr 1 s).testBit (7 * v + u) = true →
    1 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tr_spec2 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tr 2 s).testBit (7 * v + u) = true →
    2 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tr_spec3 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tr 3 s).testBit (7 * v + u) = true →
    3 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tr_spec4 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tr 4 s).testBit (7 * v + u) = true →
    4 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tr_spec5 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tr 5 s).testBit (7 * v + u) = true →
    5 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tr_spec6 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tr 6 s).testBit (7 * v + u) = true →
    6 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel

theorem tc_spec0 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tc 0 s).testBit (7 * u + v) = true →
    0 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tc_spec1 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tc 1 s).testBit (7 * u + v) = true →
    1 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tc_spec2 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tc 2 s).testBit (7 * u + v) = true →
    2 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tc_spec3 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tc 3 s).testBit (7 * u + v) = true →
    3 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tc_spec4 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tc 4 s).testBit (7 * u + v) = true →
    4 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tc_spec5 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tc 5 s).testBit (7 * u + v) = true →
    5 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel
theorem tc_spec6 : ∀ s < 128, ∀ v < 7, ∀ u < 7, (tc 6 s).testBit (7 * u + v) = true →
    6 = 2 * (u + v) % 7 ∧ s.testBit (2 * (u + 7 - v) % 7) = true := by decide +kernel

end Lovasz5.Grid
