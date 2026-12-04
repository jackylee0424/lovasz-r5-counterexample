import Lovasz5.GridSpec
import Mathlib

/-!
# Soundness of the grid computation

The *grid problem*: two 7 × 7 torus grids `A` (layer 0, coordinates `(x, y)`) and `B` (layer 1,
coordinates `(u, v)`), each an independent set of the torus `C₇ □ C₇`, such that no `A`-cell
`(x, y)` and `B`-cell `ψ(x, y)` are both used, where `ψ(x, y) = (2(x + y), 2(x - y))`.
`grid_bound` (in `GridMain.lean`) shows `|A| + |B| ≤ 33`; this file proves everything except the
finite enumeration, which enters as the hypothesis `AllChunks`.
-/

namespace Lovasz5.Grid

/-! ## Bit lemmas for 7-bit masks -/

theorem lt128_of_testBit {b : Nat} (hb : b < 128) {i : Nat} (h : b.testBit i = true) : i < 7 := by
  by_contra hi
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (n := 2) (by norm_num)
    (Nat.le_of_not_lt hi)))] at h
  exact Bool.false_ne_true h

theorem testBit_of_and_eq {b f i : Nat} (h : b &&& f = b) (hb : b.testBit i = true) :
    f.testBit i = true := by
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, hb, Bool.true_and] at this
  exact this

theorem not_testBit_of_and_eq_zero {b s i : Nat} (h : b &&& s = 0) (hb : b.testBit i = true) :
    s.testBit i = false := by
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, hb, Bool.true_and, Nat.zero_testBit] at this
  exact this

theorem and_eq_self_of {b f : Nat} (h : ∀ i, b.testBit i = true → f.testBit i = true) :
    b &&& f = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hb : b.testBit i
  · rfl
  · simp [h i hb]

theorem and_eq_zero_of {b s : Nat} (h : ∀ i, b.testBit i = true → s.testBit i = false) :
    b &&& s = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hb : b.testBit i
  · rfl
  · simp [h i hb]

theorem testBit_127 {i : Nat} (hi : i < 7) : (127 : Nat).testBit i = true := by
  have : (127 : Nat) = 2 ^ 7 - 1 := rfl
  rw [this, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem and_127 {b : Nat} (hb : b < 128) : b &&& 127 = b :=
  and_eq_self_of fun _ h => testBit_127 (lt128_of_testBit hb h)

theorem and_compl {b s : Nat} (hb : b < 128) (hs : b &&& s = 0) : b &&& (127 ^^^ s) = b :=
  and_eq_self_of fun i h => by
    rw [Nat.testBit_xor, testBit_127 (lt128_of_testBit hb h), not_testBit_of_and_eq_zero hs h]
    rfl

theorem and_and {b f m : Nat} (hf : b &&& f = b) (hm : b &&& m = b) : b &&& (f &&& m) = b :=
  and_eq_self_of fun i h => by
    rw [Nat.testBit_and, testBit_of_and_eq hf h, testBit_of_and_eq hm h]; rfl

theorem and_lt128 {f : Nat} (hf : f < 128) (m : Nat) : f &&& m < 128 := by
  rw [Nat.land_comm]; exact Nat.and_lt_two_pow m (n := 7) hf

/-! ## The path bound is an upper bound -/

theorem le_foldl_max (g : Nat → Nat) :
    ∀ (l : List Nat) (a : Nat), a ≤ l.foldl (fun acc s => max acc (g s)) a
  | [], _ => le_refl _
  | s :: l, a => le_trans (le_max_left a (g s)) (le_foldl_max g l _)

theorem le_foldl_max_of_mem (g : Nat → Nat) :
    ∀ (l : List Nat) (a x : Nat), x ∈ l → g x ≤ l.foldl (fun acc s => max acc (g s)) a
  | [], _, _, h => absurd h (List.not_mem_nil)
  | s :: l, a, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (le_max_right a (g x)) (le_foldl_max g l _)
    · exact le_foldl_max_of_mem g l _ x h

/-- An independent subset `b` of a free row `f` has at most `rowmax f` elements. -/
theorem pc7_le_rowmax {b f : Nat} (hf : f < 128) (hb : b < 128) (hi : isInd b = true)
    (hs : b &&& f = b) : pc7 b ≤ rowmax f :=
  rowmax_spec f hf b (isInd_mem b hb hi) hs

/-- `bs` fits the free rows `fs`: the same length, each `b` an independent subset of its row,
and consecutive rows disjoint. -/
def Fits : List Nat → List Nat → Prop
  | [], [] => True
  | f :: fs, b :: bs =>
    f < 128 ∧ b < 128 ∧ isInd b = true ∧ b &&& f = b ∧ (∀ c ∈ bs.head?, b &&& c = 0) ∧ Fits fs bs
  | _, _ => False

theorem pathB_sound : ∀ (fs bs : List Nat) (h m : Nat), Fits fs bs →
    (∀ b ∈ bs.head?, b &&& m = b) → (bs.map pc7).sum ≤ pathB h m fs
  | [], [], _, _, _, _ => by simp [pathB]
  | [], _ :: _, _, _, hF, _ => absurd hF id
  | _ :: _, [], _, _, hF, _ => absurd hF id
  | [f], b :: bs, h, m, hF, hm => by
    obtain ⟨hf, hb, hi, hs, -, hF'⟩ := hF
    cases bs with
    | cons _ _ => exact absurd hF' id
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pathB]
      exact pc7_le_rowmax (and_lt128 hf m) hb hi (and_and hs (hm b rfl))
  | f0 :: f1 :: rest, b0 :: bs, h, m, hF, hm => by
    obtain ⟨hf0, hb0, hi0, hs0, hc0, hF'⟩ := hF
    cases bs with
    | nil => exact absurd hF' id
    | cons b1 bs =>
    obtain ⟨hf1, hb1, hi1, hs1, hc1, hF''⟩ := hF'
    have hm0 : b0 &&& m = b0 := hm b0 rfl
    have h01 : b0 &&& b1 = 0 := hc0 b1 rfl
    simp only [List.map_cons, List.sum_cons, pathB]
    have hmem : b1 ∈ optsList f1 := opts_complete f1 hf1 b1 (isInd_mem b1 hb1 hi1) hs1
    have hrow0 : pc7 b0 ≤ rowmax (f0 &&& m &&& (127 ^^^ b1)) :=
      pc7_le_rowmax (and_lt128 (and_lt128 hf0 m) _) hb0 hi0
        (and_and (and_and hs0 hm0) (and_compl hb0 h01))
    split_ifs with h0 h1
    · -- bound row 0 alone
      have := pathB_sound (f1 :: rest) (b1 :: bs) (h / 3) 127 ⟨hf1, hb1, hi1, hs1, hc1, hF''⟩
        (fun b hb => by cases hb; exact and_127 hb1)
      have h0' : pc7 b0 ≤ rowmax (f0 &&& m) :=
        pc7_le_rowmax (and_lt128 hf0 m) hb0 hi0 (and_and hs0 hm0)
      simp only [List.map_cons, List.sum_cons] at this
      omega
    · -- branch on row 1, then cut
      have hrest := pathB_sound rest bs (h / 3) 127 hF''
        (fun b hb => and_127 (by
          cases rest with
          | nil => cases bs <;> simp_all [Fits]
          | cons f2 rest' =>
            cases bs with
            | nil => simp at hb
            | cons b2 bs' =>
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              subst hb; exact hF''.2.1))
      have hfold := le_foldl_max_of_mem
        (fun s => pc7 s + rowmax (f0 &&& m &&& (127 ^^^ s))) (optsList f1) 0 b1 hmem
      simp only at hfold
      omega
    · -- branch on row 1 and carry it into row 2
      have hrest := pathB_sound rest bs (h / 3) (127 ^^^ b1) hF''
        (fun b hb => by
          cases rest with
          | nil => cases bs <;> simp_all [Fits]
          | cons f2 rest' =>
            cases bs with
            | nil => simp at hb
            | cons b2 bs' =>
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              subst hb
              exact and_compl hF''.2.1 (by rw [Nat.land_comm]; exact hc1 _ rfl))
      have hfold := le_foldl_max_of_mem
        (fun s => pc7 s + rowmax (f0 &&& m &&& (127 ^^^ s)) + pathB (h / 3) (127 ^^^ s) rest)
        (optsList f1) 0 b1 hmem
      simp only at hfold
      omega

/-! ## Grids and row masks -/

/-- A 7 × 7 torus grid of cells, as a Boolean function. -/
abbrev Cells := Fin 7 → Fin 7 → Bool

/-- `A` is an independent set of the torus `C₇ □ C₇`. -/
def IndepT (A : Cells) : Prop := ∀ x y, A x y = true → A (x + 1) y = false ∧ A x (y + 1) = false

/-- Number of cells of `A`. -/
def gcard (A : Cells) : Nat := ∑ x, ∑ y, (A x y).toNat

/-- The 7-bit mask of a row. -/
def rowMask (b : Fin 7 → Bool) : Nat :=
  (b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 8 * (b 3).toNat + 16 * (b 4).toNat +
    32 * (b 5).toNat + 64 * (b 6).toNat

theorem vec_eta (b : Fin 7 → Bool) : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6] = b := by
  funext i; fin_cases i <;> rfl

theorem rowMask_lt (b : Fin 7 → Bool) : rowMask b < 128 := by
  unfold rowMask
  have := Bool.toNat_le (b 0); have := Bool.toNat_le (b 1); have := Bool.toNat_le (b 2)
  have := Bool.toNat_le (b 3); have := Bool.toNat_le (b 4); have := Bool.toNat_le (b 5)
  have := Bool.toNat_le (b 6)
  omega

theorem testBit_rowMask (b : Fin 7 → Bool) (i : Fin 7) : (rowMask b).testBit i = b i := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, ∀ i : Fin 7,
      (rowMask ![b0, b1, b2, b3, b4, b5, b6]).testBit i = ![b0, b1, b2, b3, b4, b5, b6] i := by
    decide +kernel
  have := key (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) i
  rwa [vec_eta] at this

theorem pc7_rowMask (b : Fin 7 → Bool) : pc7 (rowMask b) = ∑ i, (b i).toNat := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, pc7 (rowMask ![b0, b1, b2, b3, b4, b5, b6]) =
      b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat := by
    decide +kernel
  have := key (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rw [vec_eta] at this
  rw [this, Fin.sum_univ_seven]

theorem isInd_rowMask {b : Fin 7 → Bool} (h : ∀ i, b i = true → b (i + 1) = false) :
    isInd (rowMask b) = true := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      (∀ i : Fin 7, ![b0, b1, b2, b3, b4, b5, b6] i = true →
        ![b0, b1, b2, b3, b4, b5, b6] (i + 1) = false) →
      isInd (rowMask ![b0, b1, b2, b3, b4, b5, b6]) = true := by
    decide +kernel
  have := key (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rw [vec_eta] at this
  exact this h

/-- A bit set in a row mask is the bit of a cell. -/
theorem testBit_rowMask' {b : Fin 7 → Bool} {i : Nat} (h : (rowMask b).testBit i = true) :
    ∃ j : Fin 7, j.val = i ∧ b j = true :=
  ⟨⟨i, lt128_of_testBit (rowMask_lt b) h⟩, rfl, by
    rw [← testBit_rowMask b ⟨i, lt128_of_testBit (rowMask_lt b) h⟩]; exact h⟩

theorem rowMask_and_zero {b c : Fin 7 → Bool} (h : ∀ i, b i = true → c i = false) :
    rowMask b &&& rowMask c = 0 :=
  and_eq_zero_of fun i hi => by
    obtain ⟨j, rfl, hj⟩ := testBit_rowMask' hi
    rw [testBit_rowMask]; exact h j hj

theorem rowMask_sub {b : Fin 7 → Bool} {f : Nat} (h : ∀ i : Fin 7, b i = true → f.testBit i = true) :
    rowMask b &&& f = rowMask b :=
  and_eq_self_of fun i hi => by
    obtain ⟨j, rfl, hj⟩ := testBit_rowMask' hi
    exact h j hj

theorem pc7_rowMask_le {b : Fin 7 → Bool} (h : ∀ i, b i = true → b (i + 1) = false) :
    ∑ i, (b i).toNat ≤ 3 := by
  rw [← pc7_rowMask]
  exact pc7_le_three _ (isInd_mem _ (rowMask_lt b) (isInd_rowMask h))

/-! ## Leaf soundness -/

theorem fits_ofFn : ∀ (n : Nat) (F G : Fin n → Nat),
    (∀ i, F i < 128 ∧ G i < 128 ∧ isInd (G i) = true ∧ G i &&& F i = G i) →
    (∀ (i : Fin n) (h : i.val + 1 < n), G i &&& G ⟨i.val + 1, h⟩ = 0) →
    Fits (List.ofFn F) (List.ofFn G)
  | 0, _, _, _, _ => by simp [Fits]
  | n + 1, F, G, h1, h2 => by
    rw [List.ofFn_succ, List.ofFn_succ]
    obtain ⟨a, b, c, d⟩ := h1 0
    refine ⟨a, b, c, d, ?_, fits_ofFn n _ _ (fun i => h1 i.succ) ?_⟩
    · intro x hx
      cases n with
      | zero => simp at hx
      | succ n =>
        rw [List.ofFn_succ] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact h2 0 (by simp)
    · intro i hi
      exact h2 i.succ (by simp; omega)

/-- Row `v` of a B-grid, as a mask over `u`. -/
def bRow (B : Cells) (v : Fin 7) : Nat := rowMask fun u => B u v

theorem gcard_eq_sum_bRow (B : Cells) : gcard B = ∑ v, pc7 (bRow B v) := by
  simp only [bRow, pc7_rowMask, gcard]
  exact Finset.sum_comm

theorem freeOf_lt (occ v : Nat) : freeOf occ v < 128 :=
  Nat.xor_lt_two_pow (n := 7) (by norm_num) (Nat.mod_lt _ (by norm_num))

theorem rotate_bijective : ∀ kk δ : Fin 7, (δ = 1 ∨ δ = 6) →
    Function.Bijective (fun j : Fin 7 => kk + δ * j) := by decide

theorem step_eq : ∀ kk δ j : Fin 7, kk + δ * (j + 1) = kk + δ * j + δ := by decide

theorem step6 : ∀ kk j : Fin 7, kk + 6 * j + 6 + 1 = kk + 6 * j := by decide

theorem rows_bound (occ : Nat) (kk δ : Fin 7) (hδ : δ = 1 ∨ δ = 6) (hh : Nat) (B : Cells)
    (hB : IndepT B) (hF : ∀ u v : Fin 7, B u v = true → (freeOf occ v).testBit u = true) :
    gcard B ≤ pathB hh 127 (List.ofFn fun j : Fin 7 => freeOf occ (kk + δ * j).val) := by
  have hsum : gcard B = ((List.ofFn fun j : Fin 7 => bRow B (kk + δ * j)).map pc7).sum := by
    rw [List.map_ofFn, List.sum_ofFn, gcard_eq_sum_bRow]
    exact ((rotate_bijective kk δ hδ).sum_comp (fun v => pc7 (bRow B v))).symm
  rw [hsum]
  apply pathB_sound _ _ hh 127
  · apply fits_ofFn 7
    · intro j
      refine ⟨freeOf_lt _ _, rowMask_lt _, isInd_rowMask fun u hu => (hB u _ hu).1,
        rowMask_sub fun u hu => hF u _ hu⟩
    · intro j hj
      apply rowMask_and_zero
      intro u hu
      have hstep : kk + δ * (⟨j.val + 1, hj⟩ : Fin 7) = kk + δ * j + δ := by
        have : (⟨j.val + 1, hj⟩ : Fin 7) = j + 1 := by
          ext; simp [Fin.val_add]; omega
        rw [this]; exact step_eq kk δ j
      rw [hstep]
      rcases hδ with rfl | rfl
      · exact (hB u _ hu).2
      · cases hb : B u (kk + 6 * j + 6)
        · rfl
        · have := (hB u _ hb).2
          rw [step6 kk j, hu] at this
          exact absurd this (by decide)
  · intro b hb
    rw [List.ofFn_succ] at hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact and_127 (rowMask_lt _)

theorem leafRows_eq (occ k d : Nat) (hk : k < 7) (hd : d < 7) :
    leafRows occ k d = List.ofFn fun j : Fin 7 =>
      freeOf occ ((⟨k, hk⟩ : Fin 7) + (⟨d, hd⟩ : Fin 7) * j).val := by
  have : ∀ j : Fin 7, ((⟨k, hk⟩ : Fin 7) + (⟨d, hd⟩ : Fin 7) * j).val = (k + d * j.val) % 7 := by
    intro j; rw [Fin.val_add, Fin.val_mul, Nat.add_mod_mod]
  simp only [this]
  rfl

theorem gcard_transpose (B : Cells) : gcard (fun u v => B v u) = gcard B := by
  unfold gcard; exact Finset.sum_comm

theorem indepT_transpose {B : Cells} (hB : IndepT B) : IndepT (fun u v => B v u) :=
  fun x y h => ⟨(hB y x h).2, (hB y x h).1⟩

/-- **Leaf soundness**: if `leafOK` accepts, every independent `B` on the free cells has fewer
than `need` cells. -/
theorem leafOK_sound {occR occC need h : Nat} (hok : leafOK occR occC need h = true) (B : Cells)
    (hB : IndepT B) (hR : ∀ u v : Fin 7, B u v = true → (freeOf occR v).testBit u = true)
    (hC : ∀ u v : Fin 7, B u v = true → (freeOf occC u).testBit v = true) : gcard B < need := by
  unfold leafOK at hok
  rw [decide_eq_true_eq] at hok
  have hk : (h / 2) % 7 < 7 := Nat.mod_lt _ (by norm_num)
  obtain ⟨d, hd7, hδ, hdeq⟩ : ∃ d, ∃ hd : d < 7, ((⟨d, hd⟩ : Fin 7) = 1 ∨ (⟨d, hd⟩ : Fin 7) = 6) ∧
      (if (h / 14) % 2 = 0 then 1 else 6) = d := by
    split_ifs
    · exact ⟨1, by norm_num, Or.inl rfl, rfl⟩
    · exact ⟨6, by norm_num, Or.inr rfl, rfl⟩
  rw [hdeq] at hok
  generalize hocc : (if h % 2 = 0 then occR else occC) = occ at hok
  rw [leafRows_eq _ _ _ hk hd7] at hok
  by_cases h2 : h % 2 = 0
  · rw [if_pos h2] at hocc
    subst hocc
    exact lt_of_le_of_lt (rows_bound occR _ _ hδ _ B hB hR) hok
  · rw [if_neg h2] at hocc
    subst hocc
    have := rows_bound occC ⟨h / 2 % 7, hk⟩ _ hδ (h / 28) (fun u v => B v u) (indepT_transpose hB)
      (fun u v huv => hC v u huv)
    rw [gcard_transpose] at this
    exact lt_of_le_of_lt this hok

/-! ## The blocked cells -/

/-- The rung map: A-cell `(x, y)` is joined to B-cell `ψ(x, y)`. -/
def psi (x y : Fin 7) : Fin 7 × Fin 7 := (2 * (x + y), 2 * (x - y))

theorem psi_val : ∀ u v : Fin 7, ((psi u v).1).val = 2 * (u.val + v.val) % 7 ∧
    ((psi u v).2).val = 2 * (u.val + 7 - v.val) % 7 := by decide

theorem psi_psi : ∀ x y : Fin 7, psi (psi x y).1 (psi x y).2 = (x, y) := by decide

theorem testBit_freeOf (occ v u : Nat) (hu : u < 7) :
    (freeOf occ v).testBit u = !(occ.testBit (7 * v + u)) := by
  unfold freeOf
  rw [Nat.testBit_xor, testBit_127 hu, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  simp [hu]

theorem cell_of_spec {A : Cells} {X : Fin 7} {u v : Fin 7}
    (h : X.val = 2 * (u.val + v.val) % 7 ∧
      (rowMask (A X)).testBit (2 * (u.val + 7 - v.val) % 7) = true) :
    A (psi u v).1 (psi u v).2 = true := by
  obtain ⟨h1, h2⟩ := h
  have e1 : (psi u v).1 = X := Fin.ext ((psi_val u v).1.trans h1.symm)
  rw [e1]
  have := testBit_rowMask (A X) (psi u v).2
  rw [(psi_val u v).2] at this
  rw [← this]; exact h2

theorem occR_spec (A : Cells) (u v : Fin 7)
    (h : (tr 0 (rowMask (A 0)) ||| tr 1 (rowMask (A 1)) ||| tr 2 (rowMask (A 2)) |||
      tr 3 (rowMask (A 3)) ||| tr 4 (rowMask (A 4)) ||| tr 5 (rowMask (A 5)) |||
      tr 6 (rowMask (A 6))).testBit (7 * v + u) = true) :
    A (psi u v).1 (psi u v).2 = true := by
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  have hv := v.isLt; have hu := u.isLt
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact cell_of_spec (X := 0) (tr_spec0 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 1) (tr_spec1 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 2) (tr_spec2 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 3) (tr_spec3 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 4) (tr_spec4 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 5) (tr_spec5 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 6) (tr_spec6 _ (rowMask_lt _) _ hv _ hu h)

theorem occC_spec (A : Cells) (u v : Fin 7)
    (h : (tc 0 (rowMask (A 0)) ||| tc 1 (rowMask (A 1)) ||| tc 2 (rowMask (A 2)) |||
      tc 3 (rowMask (A 3)) ||| tc 4 (rowMask (A 4)) ||| tc 5 (rowMask (A 5)) |||
      tc 6 (rowMask (A 6))).testBit (7 * u + v) = true) :
    A (psi u v).1 (psi u v).2 = true := by
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  have hv := v.isLt; have hu := u.isLt
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact cell_of_spec (X := 0) (tc_spec0 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 1) (tc_spec1 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 2) (tc_spec2 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 3) (tc_spec3 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 4) (tc_spec4 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 5) (tc_spec5 _ (rowMask_lt _) _ hv _ hu h)
  · exact cell_of_spec (X := 6) (tc_spec6 _ (rowMask_lt _) _ hv _ hu h)

/-! ## The enumeration -/

theorem forOpts_sound_aux {body : Nat → Nat → Bool × Nat} : ∀ (l : List Nat) (acc : Bool × Nat),
    (l.foldl (fun acc s => if acc.1 then body s acc.2 else acc) acc).1 = true →
      acc.1 = true ∧ ∀ s ∈ l, ∃ H', (body s H').1 = true
  | [], acc, h => ⟨h, fun _ hs => absurd hs List.not_mem_nil⟩
  | s :: l, acc, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := forOpts_sound_aux l _ h
    by_cases hacc : acc.1 = true
    · rw [if_pos hacc] at h1
      refine ⟨hacc, fun t ht => ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨_, h1⟩
      · exact h2 t ht
    · rw [if_neg hacc] at h1
      exact absurd h1 hacc

theorem forOpts_sound {l : List Nat} {H : Nat} {body : Nat → Nat → Bool × Nat}
    (h : (forOpts l H body).1 = true) : ∀ s ∈ l, ∃ H', (body s H').1 = true :=
  (forOpts_sound_aux l _ h).2

/-- The finite enumeration: every chunk has an accepted hint stream. Proved in `GridAll.lean`. -/
def AllChunks : Prop :=
  ∀ a1 ∈ optsList (127 ^^^ a0), ∀ a2 ∈ optsList (127 ^^^ a1), ∃ H, (chunk a1 a2 H).1 = true

theorem chunk_sound {a1 a2 H : Nat} (h : (chunk a1 a2 H).1 = true) {a3 a4 a5 a6 : Nat}
    (h3 : a3 ∈ optsList (127 ^^^ a2)) (h4 : a4 ∈ optsList (127 ^^^ a3))
    (h5 : a5 ∈ optsList (127 ^^^ a4)) (h6 : a6 ∈ optsList (127 ^^^ (a5 ||| a0)))
    (p4 : pc7 a4 ≤ 3) (p5 : pc7 a5 ≤ 3) (p6 : pc7 a6 ≤ 3)
    (hz : 17 ≤ 3 + pc7 a1 + pc7 a2 + pc7 a3 + pc7 a4 + pc7 a5 + pc7 a6) :
    ∃ h', leafOK
      (tr 0 a0 ||| tr 1 a1 ||| tr 2 a2 ||| tr 3 a3 ||| tr 4 a4 ||| tr 5 a5 ||| tr 6 a6)
      (tc 0 a0 ||| tc 1 a1 ||| tc 2 a2 ||| tc 3 a3 ||| tc 4 a4 ||| tc 5 a5 ||| tc 6 a6)
      (34 - (3 + pc7 a1 + pc7 a2 + pc7 a3 + pc7 a4 + pc7 a5 + pc7 a6)) h' = true := by
  unfold chunk at h
  obtain ⟨H3, h⟩ := forOpts_sound h a3 h3
  try simp only at h
  rw [if_neg (by omega)] at h
  obtain ⟨H4, h⟩ := forOpts_sound h a4 h4
  try simp only at h
  rw [if_neg (by omega)] at h
  obtain ⟨H5, h⟩ := forOpts_sound h a5 h5
  try simp only at h
  rw [if_neg (by omega)] at h
  obtain ⟨H6, h⟩ := forOpts_sound h a6 h6
  try simp only at h
  rw [if_neg (by omega)] at h
  exact ⟨_, h⟩

/-! ## The core case: row 0 of `A` is `{0, 2, 4}` and `|A| ≥ 17` -/

/-- The rung condition. -/
def Rung (A B : Cells) : Prop := ∀ x y, A x y = true → B (psi x y).1 (psi x y).2 = false

theorem gcard_eq_sum_rows (A : Cells) : gcard A = ∑ x, pc7 (rowMask (A x)) := by
  simp only [gcard, pc7_rowMask]

theorem rows_disjoint {A : Cells} (hA : IndepT A) (x : Fin 7) :
    rowMask (A (x + 1)) &&& rowMask (A x) = 0 :=
  rowMask_and_zero fun y hy => by
    cases h : A x y
    · rfl
    · rw [(hA x y h).1] at hy; exact absurd hy (by decide)

theorem next_row_mem {A : Cells} (hA : IndepT A) (x : Fin 7) :
    rowMask (A (x + 1)) ∈ optsList (127 ^^^ rowMask (A x)) :=
  opts_complete _ (Nat.xor_lt_two_pow (n := 7) (by norm_num) (rowMask_lt _)) _
    (isInd_mem _ (rowMask_lt _) (isInd_rowMask fun y hy => (hA _ y hy).2))
    (and_compl (rowMask_lt _) (rows_disjoint hA x))

theorem grid_core (hall : AllChunks) {A B : Cells} (hA : IndepT A) (hB : IndepT B)
    (hAB : Rung A B) (h0 : rowMask (A 0) = a0) (h17 : 17 ≤ gcard A) :
    gcard A + gcard B ≤ 33 := by
  have pc3 : ∀ x, pc7 (rowMask (A x)) ≤ 3 := fun x =>
    pc7_le_three _ (isInd_mem _ (rowMask_lt _) (isInd_rowMask fun y hy => (hA x y hy).2))
  have hsum : gcard A = 3 + pc7 (rowMask (A 1)) + pc7 (rowMask (A 2)) + pc7 (rowMask (A 3)) +
      pc7 (rowMask (A 4)) + pc7 (rowMask (A 5)) + pc7 (rowMask (A 6)) := by
    rw [gcard_eq_sum_rows, Fin.sum_univ_seven, h0, pc7_a0]
  have m1 := next_row_mem hA 0
  have m2 := next_row_mem hA 1
  have m3 := next_row_mem hA 2
  have m4 := next_row_mem hA 3
  have m5 := next_row_mem hA 4
  rw [h0] at m1
  have m6 : rowMask (A 6) ∈ optsList (127 ^^^ (rowMask (A 5) ||| a0)) := by
    have d5 := rows_disjoint hA 5
    have d6 := rows_disjoint hA 6
    rw [show (6 : Fin 7) + 1 = 0 from rfl, h0] at d6
    rw [show (5 : Fin 7) + 1 = 6 from rfl] at d5
    refine opts_complete _ (Nat.xor_lt_two_pow (n := 7) (by norm_num) ?_) _
      (isInd_mem _ (rowMask_lt _) (isInd_rowMask fun y hy => (hA _ y hy).2))
      (and_compl (rowMask_lt _) ?_)
    · exact Nat.or_lt_two_pow (rowMask_lt _) (by decide)
    · apply and_eq_zero_of
      intro i hi
      rw [Nat.testBit_or, not_testBit_of_and_eq_zero d5 hi,
        not_testBit_of_and_eq_zero (by rw [Nat.land_comm]; exact d6) hi]
      rfl
  simp only [show (0 : Fin 7) + 1 = 1 from rfl, show (1 : Fin 7) + 1 = 2 from rfl,
    show (2 : Fin 7) + 1 = 3 from rfl, show (3 : Fin 7) + 1 = 4 from rfl,
    show (4 : Fin 7) + 1 = 5 from rfl] at m1 m2 m3 m4 m5
  have hle21 : gcard A ≤ 21 := by
    rw [hsum]; have := pc3 1; have := pc3 2; have := pc3 3; have := pc3 4; have := pc3 5
    have := pc3 6; omega
  obtain ⟨H, hH⟩ := hall _ m1 _ m2
  obtain ⟨h', hleaf⟩ := chunk_sound hH m3 m4 m5 m6 (pc3 4) (pc3 5) (pc3 6) (by omega)
  rw [← hsum, ← h0] at hleaf
  have hlt := leafOK_sound hleaf B hB
    (fun u v huv => by
      rw [testBit_freeOf _ _ _ u.isLt]
      cases hb : (tr 0 (rowMask (A 0)) ||| tr 1 (rowMask (A 1)) ||| tr 2 (rowMask (A 2)) |||
          tr 3 (rowMask (A 3)) ||| tr 4 (rowMask (A 4)) ||| tr 5 (rowMask (A 5)) |||
          tr 6 (rowMask (A 6))).testBit (7 * v + u)
      · rfl
      · have hA' := occR_spec A u v hb
        have := hAB _ _ hA'
        rw [psi_psi, huv] at this
        exact absurd this (by decide))
    (fun u v huv => by
      rw [testBit_freeOf _ _ _ v.isLt]
      cases hb : (tc 0 (rowMask (A 0)) ||| tc 1 (rowMask (A 1)) ||| tc 2 (rowMask (A 2)) |||
          tc 3 (rowMask (A 3)) ||| tc 4 (rowMask (A 4)) ||| tc 5 (rowMask (A 5)) |||
          tc 6 (rowMask (A 6))).testBit (7 * u + v)
      · rfl
      · have hA' := occC_spec A u v hb
        have := hAB _ _ hA'
        rw [psi_psi, huv] at this
        exact absurd this (by decide))
  omega

/-! ## Symmetry: reduce to the core case -/

theorem psi_add : ∀ x y tx ty : Fin 7,
    psi (x + tx) (y + ty) = ((psi x y).1 + (psi tx ty).1, (psi x y).2 + (psi tx ty).2) := by
  decide +kernel

/-- Translating both grids (by `t` on `A` and by `ψ t` on `B`) preserves everything. -/
theorem translate {A B : Cells} (hA : IndepT A) (hB : IndepT B) (hAB : Rung A B) (tx ty : Fin 7) :
    IndepT (fun x y => A (x + tx) (y + ty)) ∧
    IndepT (fun u v => B (u + (psi tx ty).1) (v + (psi tx ty).2)) ∧
    Rung (fun x y => A (x + tx) (y + ty)) (fun u v => B (u + (psi tx ty).1) (v + (psi tx ty).2)) ∧
    gcard (fun x y => A (x + tx) (y + ty)) = gcard A ∧
    gcard (fun u v => B (u + (psi tx ty).1) (v + (psi tx ty).2)) = gcard B := by
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun x y h => ?_, ?_, ?_⟩
  · have := hA _ _ h
    simp only [add_right_comm x 1 tx, add_right_comm y 1 ty]
    exact this
  · have := hB _ _ h
    simp only [add_right_comm x 1, add_right_comm y 1]
    exact this
  · have := hAB _ _ h
    rw [psi_add] at this
    exact this
  · unfold gcard
    calc ∑ x, ∑ y, (A (x + tx) (y + ty)).toNat = ∑ x, ∑ y, (A (x + tx) y).toNat :=
          Finset.sum_congr rfl fun x _ =>
            Equiv.sum_comp (Equiv.addRight ty) (fun y => (A (x + tx) y).toNat)
      _ = ∑ x, ∑ y, (A x y).toNat :=
          Equiv.sum_comp (Equiv.addRight tx) (fun x => ∑ y, (A x y).toNat)
  · unfold gcard
    calc ∑ x, ∑ y, (B (x + (psi tx ty).1) (y + (psi tx ty).2)).toNat
          = ∑ x, ∑ y, (B (x + (psi tx ty).1) y).toNat :=
          Finset.sum_congr rfl fun x _ =>
            Equiv.sum_comp (Equiv.addRight (psi tx ty).2) (fun y => (B (x + (psi tx ty).1) y).toNat)
      _ = ∑ x, ∑ y, (B x y).toNat :=
          Equiv.sum_comp (Equiv.addRight (psi tx ty).1) (fun x => ∑ y, (B x y).toNat)

/-- Swapping the two layers preserves everything (`ψ` is an involution). -/
theorem rung_swap {A B : Cells} (hAB : Rung A B) : Rung B A := by
  intro u v h
  cases hA : A (psi u v).1 (psi u v).2
  · rfl
  · have := hAB _ _ hA
    rw [psi_psi, h] at this
    exact absurd this (by decide)

theorem triple_rot : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    (∀ i : Fin 7, ![b0, b1, b2, b3, b4, b5, b6] i = true →
      ![b0, b1, b2, b3, b4, b5, b6] (i + 1) = false) →
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat = 3 →
    ∃ k : Fin 7, ∀ y : Fin 7, ![b0, b1, b2, b3, b4, b5, b6] (y + k) =
      decide (y = 0 ∨ y = 2 ∨ y = 4) := by
  decide +kernel

theorem rowMask_a0 : rowMask (fun y : Fin 7 => decide (y = 0 ∨ y = 2 ∨ y = 4)) = a0 := by
  decide

theorem bound_of_big (hall : AllChunks) {A B : Cells} (hA : IndepT A) (hB : IndepT B)
    (hAB : Rung A B) (h17 : 17 ≤ gcard A) : gcard A + gcard B ≤ 33 := by
  -- some row holds 3 cells
  have hrow : ∀ x, ∑ y, (A x y).toNat ≤ 3 := fun x => pc7_rowMask_le fun y hy => (hA x y hy).2
  obtain ⟨x0, hx0⟩ : ∃ x0, ∑ y, (A x0 y).toNat = 3 := by
    by_contra hne
    push Not at hne
    have : gcard A ≤ ∑ _x : Fin 7, 2 := by
      unfold gcard
      exact Finset.sum_le_sum fun x _ => by have := hrow x; have := hne x; omega
    simp at this
    omega
  rw [Fin.sum_univ_seven] at hx0
  obtain ⟨k, hk⟩ := triple_rot (A x0 0) (A x0 1) (A x0 2) (A x0 3) (A x0 4) (A x0 5) (A x0 6)
    (by rw [vec_eta]; exact fun i hi => (hA x0 i hi).2) hx0
  rw [vec_eta] at hk
  obtain ⟨hA', hB', hAB', hcA, hcB⟩ := translate hA hB hAB x0 k
  have h0 : rowMask ((fun x y => A (x + x0) (y + k)) 0) = a0 := by
    rw [← rowMask_a0]
    congr 1
    funext y
    simp only [zero_add]
    exact hk y
  have := grid_core hall hA' hB' hAB' h0 (by rw [hcA]; exact h17)
  rwa [hcA, hcB] at this

/-- **The grid bound**, given the finite enumeration. -/
theorem grid_bound_of (hall : AllChunks) {A B : Cells} (hA : IndepT A) (hB : IndepT B)
    (hAB : Rung A B) : gcard A + gcard B ≤ 33 := by
  by_cases h1 : 17 ≤ gcard A
  · exact bound_of_big hall hA hB hAB h1
  by_cases h2 : 17 ≤ gcard B
  · have := bound_of_big hall hB hA (rung_swap hAB) h2
    omega
  omega

end Lovasz5.Grid
