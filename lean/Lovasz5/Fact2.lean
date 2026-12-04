import Lovasz5.CoverSound
import Lovasz5.AutData
import Mathlib

/-!
# Fact 2: deleting any 4 vertices of the witness leaves 33 disjoint edges

Symmetry: an *automorphism* is a map `ρ` on hyperedges with a label map `π` such that each
hyperedge `ρ v` is contained in `π(v)`, together with a right inverse `σ` of `π`. If 33 disjoint
hyperedges avoid `σ(S)`, their images avoid `S` (`Good.of_aut`). Five such maps are checked from
the data; words in them move any label to one of two anchors `0, 4`, and then a second label to
one of a few representatives. The covering certificates (`CoverAll.lean`) handle the rest.
-/

namespace Lovasz5

/-- A candidate automorphism: hyperedge map, label map, and a right inverse of the label map. -/
structure Aut where
  ρ : Fin 98 → Fin 98
  π : Fin 245 → Fin 245
  σ : Fin 245 → Fin 245

/-- Each hyperedge `ρ v` lies inside `π(v)`, and `π ∘ σ = id`. -/
def IsAut (a : Aut) : Prop := (∀ v, star (a.ρ v) ⊆ (star v).image a.π) ∧ ∀ e, a.π (a.σ e) = e

/-- `a` after `b`. -/
def Aut.comp (a b : Aut) : Aut := ⟨a.ρ ∘ b.ρ, a.π ∘ b.π, b.σ ∘ a.σ⟩

/-- The identity. -/
def Aut.id : Aut := ⟨fun v => v, fun e => e, fun e => e⟩

theorem IsAut.id : IsAut Aut.id := ⟨fun v => by simp [Aut.id], fun _ => rfl⟩

theorem IsAut.comp {a b : Aut} (ha : IsAut a) (hb : IsAut b) : IsAut (a.comp b) := by
  refine ⟨fun v => ?_, fun e => ?_⟩
  · calc star (a.ρ (b.ρ v)) ⊆ (star (b.ρ v)).image a.π := ha.1 _
      _ ⊆ ((star v).image b.π).image a.π := Finset.image_subset_image (hb.1 v)
      _ = (star v).image (a.comp b).π := by rw [Finset.image_image]; rfl
  · simp only [Aut.comp, Function.comp]
    rw [hb.2, ha.2]

theorem IsAut.π_injective {a : Aut} (ha : IsAut a) : Function.Injective a.π :=
  Finite.injective_iff_surjective.2 fun e => ⟨a.σ e, ha.2 e⟩

theorem IsAut.σ_injective {a : Aut} (ha : IsAut a) : Function.Injective a.σ :=
  fun x y h => by rw [← ha.2 x, ← ha.2 y, h]

/-- **Transfer along an automorphism.** -/
theorem Good.of_aut {a : Aut} (ha : IsAut a) {S : Finset (Fin 245)} (h : Good (S.image a.σ)) :
    Good S := by
  classical
  obtain ⟨I, hc, hd, hav⟩ := h
  have hπ := ha.π_injective
  -- images of disjoint hyperedges are disjoint
  have hdisj : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → Disjoint (star (a.ρ v)) (star (a.ρ w)) :=
    fun v hv w hw hvw =>
      ((Finset.disjoint_image hπ).2 (hd v hv w hw hvw)).mono (ha.1 v) (ha.1 w)
  have hinj : Set.InjOn a.ρ I := by
    intro v hv w hw hvw
    by_contra hne
    have := hdisj v hv w hw hne
    rw [hvw, disjoint_self, Finset.bot_eq_empty] at this
    exact (star_nonempty _).ne_empty this
  refine ⟨I.image a.ρ, by rw [Finset.card_image_of_injOn hinj, hc], ?_, ?_⟩
  · intro v' hv' w' hw' hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    exact hdisj v hv w hw fun h => hne (h ▸ rfl)
  · intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    rw [Finset.disjoint_left]
    intro e he heS
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 (ha.1 v he)
    have : a.σ (a.π e0) = e0 := hπ (ha.2 _)
    have hmem : e0 ∈ S.image a.σ := Finset.mem_image.2 ⟨_, heS, this⟩
    exact Finset.disjoint_left.1 (hav v hv) he0 hmem

/-! ## The five generators, checked -/

namespace Aut

def rhoPk (g v : Nat) : Nat := (rhoData >>> (7 * (98 * g + v))) % 128
def piPk (g e : Nat) : Nat := (piData >>> (8 * (245 * g + e))) % 256
def sigPk (g e : Nat) : Nat := (sigData >>> (8 * (245 * g + e))) % 256

/-- Generator `g` as a candidate automorphism. -/
def gen (g : Nat) : Aut :=
  ⟨fun v => Fin.ofNat 98 (rhoPk g v), fun e => Fin.ofNat 245 (piPk g e),
    fun e => Fin.ofNat 245 (sigPk g e)⟩

/-- The kernel check that generator `g` is an automorphism. -/
def genCheck (g : Nat) : Bool :=
  ((List.range 98).all fun v => rhoPk g v < 98 &&
    (List.range 5).all fun j => (List.range 5).any fun i => ePk (rhoPk g v) j == piPk g (ePk v i)) &&
  ((List.range 245).all fun e => piPk g e < 245 && sigPk g e < 245 && piPk g (sigPk g e) == e)

theorem genCheck_ok : ∀ g < 5, genCheck g = true := by decide +kernel

theorem gen_isAut {g : Nat} (hg : g < 5) : IsAut (gen g) := by
  have h := genCheck_ok g hg
  simp only [genCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun v => ?_, fun e => ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := mem_star.1 hx
    obtain ⟨hlt, hj⟩ := h1 v v.isLt
    obtain ⟨i, hi, hij⟩ := hj j j.isLt
    refine Finset.mem_image.2 ⟨E v ⟨i, hi⟩, E_mem_star v _, ?_⟩
    apply Fin.ext
    have e1 := E_val_eq v ⟨i, hi⟩
    have e2 := E_val_eq (Fin.ofNat 98 (rhoPk g v)) j
    simp only [gen, Fin.val_ofNat, Nat.mod_eq_of_lt hlt] at e1 e2 ⊢
    rw [e1, e2, ← hij, Nat.mod_eq_of_lt]
    have := (E (Fin.ofNat 98 (rhoPk g v)) j).isLt
    rw [e2] at this
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] using this
  · obtain ⟨⟨hp, hs⟩, he⟩ := h2 e e.isLt
    apply Fin.ext
    simp only [gen, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt hs, he, Nat.mod_eq_of_lt e.isLt]

/-- Generator `g`, or the identity when `g ≥ 5`. -/
def genS (g : Nat) : Aut := if g < 5 then gen g else Aut.id

theorem genS_isAut (g : Nat) : IsAut (genS g) := by
  unfold genS; split_ifs with h
  · exact gen_isAut h
  · exact IsAut.id

/-- Decode a word: 3-bit digits `g + 1`, ending at a zero digit. -/
def decodeWord : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n % 8 = 0 then [] else (n % 8 - 1) :: decodeWord k (n / 8)

/-- The automorphism of a word. -/
def wordAut : List Nat → Aut
  | [] => Aut.id
  | g :: w => (genS g).comp (wordAut w)

theorem wordAut_isAut : ∀ w, IsAut (wordAut w)
  | [] => IsAut.id
  | g :: w => (genS_isAut g).comp (wordAut_isAut w)

def w1 (e : Nat) : List Nat := decodeWord 8 ((w1Data >>> (24 * e)) % 2 ^ 24)
def w20 (e : Nat) : List Nat := decodeWord 8 ((w2Data0 >>> (24 * e)) % 2 ^ 24)
def w24 (e : Nat) : List Nat := decodeWord 8 ((w2Data4 >>> (24 * e)) % 2 ^ 24)

/-- Every label is moved to one of the two anchors. -/
theorem stage1 : ∀ e : Fin 245,
    ((wordAut (w1 e)).σ e).val = 0 ∨ ((wordAut (w1 e)).σ e).val = 4 := by decide +kernel

/-- Words fixing anchor 0 move every label into `reps0`. -/
theorem stage2_0 : ∀ e : Fin 245, ((wordAut (w20 e)).σ 0).val = 0 ∧
    ((wordAut (w20 e)).σ e).val ∈ reps0 := by decide +kernel

/-- Words fixing anchor 4 move every label into `reps4`. -/
theorem stage2_4 : ∀ e : Fin 245, ((wordAut (w24 e)).σ 4).val = 4 ∧
    ((wordAut (w24 e)).σ e).val ∈ reps4 := by decide +kernel

end Aut

/-! ## Fact 2 -/

theorem card_le_two_subset {T : Finset (Fin 245)} (h : T.card ≤ 2) :
    ∃ x y : Fin 245, T ⊆ {x, y} := by
  classical
  rcases Nat.lt_or_ge T.card 2 with h1 | h1
  · rcases Nat.lt_or_ge T.card 1 with h0 | h0
    · refine ⟨0, 0, ?_⟩
      rw [Finset.card_eq_zero.1 (show T.card = 0 by omega)]; exact Finset.empty_subset _
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show T.card = 1 by omega)
      exact ⟨x, x, by rw [hx]; simp⟩
  · obtain ⟨x, y, -, hxy⟩ := Finset.card_eq_two.1 (show T.card = 2 by omega)
    exact ⟨x, y, hxy.le⟩

/-- `Good S` for every `S` containing the anchor `a` and a representative `r`. -/
theorem good_of_anchor {a : Fin 245} (hcov : ∀ r ∈ (if a.val = 0 then Aut.reps0 else Aut.reps4),
      ∃ n D, Cover.coverOK a r n D = true)
    (ha : a.val = 0 ∨ a.val = 4) {S : Finset (Fin 245)} (hS : S.card ≤ 4) (haS : a ∈ S) :
    Good S := by
  classical
  -- the second-stage words for this anchor
  let w2 : Nat → List Nat := if a.val = 0 then Aut.w20 else Aut.w24
  have hw2 : ∀ e : Fin 245, (Aut.wordAut (w2 e)).σ a = a ∧
      ((Aut.wordAut (w2 e)).σ e).val ∈ (if a.val = 0 then Aut.reps0 else Aut.reps4) := by
    intro e
    rcases ha with h | h
    · have := Aut.stage2_0 e
      have ha0 : a = 0 := Fin.ext h
      subst ha0
      simp only [w2, if_pos h] at this ⊢
      exact ⟨Fin.ext this.1, this.2⟩
    · have := Aut.stage2_4 e
      have ha4 : a = 4 := Fin.ext h
      subst ha4
      simp only [w2, if_neg (by decide : ¬ (4 : Fin 245).val = 0)] at this ⊢
      exact ⟨Fin.ext this.1, this.2⟩
  have cover : ∀ r : Fin 245, r.val ∈ (if a.val = 0 then Aut.reps0 else Aut.reps4) →
      ∀ e2 e3 : Fin 245, Good {a, r, e2, e3} := by
    intro r hr e2 e3
    obtain ⟨n, D, hD⟩ := hcov r hr
    exact Cover.coverOK_sound hD a.isLt r.isLt e2 e3
  by_cases hex : ∃ e1 ∈ S, e1 ≠ a
  · obtain ⟨e1, he1, hne⟩ := hex
    set b := Aut.wordAut (w2 e1)
    have hb := Aut.wordAut_isAut (w2 e1)
    obtain ⟨hfix, hrep⟩ := hw2 e1
    apply Good.of_aut hb
    set r := b.σ e1
    have hra : r ≠ a := fun h => hne (hb.σ_injective (h.trans hfix.symm))
    have hT : S.image b.σ ⊆ {a, r} ∪ (S.image b.σ \ {a, r}) := by
      intro x hx; by_cases h : x ∈ ({a, r} : Finset (Fin 245))
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
    have hcard : (S.image b.σ \ {a, r}).card ≤ 2 := by
      have hsub : ({a, r} : Finset (Fin 245)) ⊆ S.image b.σ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_image.2 ⟨_, haS, hfix⟩
        · exact Finset.mem_image.2 ⟨_, he1, rfl⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hra.symm]
      have := Finset.card_image_le (s := S) (f := b.σ)
      omega
    obtain ⟨x, y, hxy⟩ := card_le_two_subset hcard
    refine Good.mono ?_ (cover r hrep x y)
    intro z hz
    rcases Finset.mem_union.1 (hT hz) with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h <;> simp [h]
    · have := hxy h
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | h <;> simp [h]
  · push Not at hex
    have hSa : S ⊆ {a, a, a, a} := by
      intro x hx; simp [hex x hx]
    -- any representative works
    have hr0 : ∃ r : Fin 245, r.val ∈ (if a.val = 0 then Aut.reps0 else Aut.reps4) := by
      rcases ha with h | h
      · exact ⟨0, by simp [h, Aut.reps0]⟩
      · exact ⟨0, by simp [h, Aut.reps4]⟩
    obtain ⟨r, hr⟩ := hr0
    exact Good.mono (fun x hx => by have := hSa hx; simp at this ⊢; simp [this]) (cover r hr a a)

/-- **Fact 2**, given the covering certificates. -/
theorem good_of_card_le_four
    (hc0 : ∀ r ∈ Aut.reps0, ∃ n D, Cover.coverOK 0 r n D = true)
    (hc4 : ∀ r ∈ Aut.reps4, ∃ n D, Cover.coverOK 4 r n D = true)
    {S : Finset (Fin 245)} (hS : S.card ≤ 4) : Good S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · -- the empty set: use any certificate
    obtain ⟨n, D, hD⟩ := hc0 0 (by simp [Aut.reps0])
    exact Good.mono (Finset.empty_subset _) (Cover.coverOK_sound hD (by norm_num) (by norm_num) 0 0)
  set b := Aut.wordAut (Aut.w1 e)
  have hb := Aut.wordAut_isAut (Aut.w1 e)
  apply Good.of_aut hb
  have hcardS : (S.image b.σ).card ≤ 4 := le_trans Finset.card_image_le hS
  have hmem : b.σ e ∈ S.image b.σ := Finset.mem_image.2 ⟨e, he, rfl⟩
  have ha := Aut.stage1 e
  refine good_of_anchor ?_ ha hcardS hmem
  rcases ha with h | h
  · rw [if_pos h]
    intro r hr
    rw [h]; exact hc0 r hr
  · rw [if_neg (by omega)]
    intro r hr
    rw [h]; exact hc4 r hr

/-- From 33 disjoint hyperedges avoiding `S` to the matching number of `H - S`. -/
theorem nu_delete_ge {S : Finset (Fin 245)} (h : Good S) :
    33 ≤ matchingNumber (deleteVertices torusH.edges S) := by
  classical
  obtain ⟨I, hc, hd, hav⟩ := h
  have hinj : Set.InjOn star I := by
    intro v hv w hw hvw
    by_contra hne
    have := hd v hv w hw hne
    rw [hvw, disjoint_self, Finset.bot_eq_empty] at this
    exact (star_nonempty _).ne_empty this
  have hM : IsMatching (I.image star) := by
    intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hd v hv w hw fun h => hxy (h ▸ rfl)
  have hsub : I.image star ⊆ deleteVertices torusH.edges S := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩, hav v hv⟩
  have := card_le_matchingNumber hsub hM
  rwa [Finset.card_image_of_injOn hinj, hc] at this

end Lovasz5
