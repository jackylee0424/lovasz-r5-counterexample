import Lovasz5.CoverCompute

/-!
# Soundness of the covering check

`Good S` says that 33 pairwise disjoint hyperedges avoid the label set `S`.
`coverOK_sound`: if `coverOK a r n D` evaluates to `true`, then `Good {a, r, e2, e3}` for all
labels `e2, e3`.
-/

namespace Lovasz5

/-- 33 pairwise disjoint hyperedges, all disjoint from `S`. -/
def Good (S : Finset (Fin 245)) : Prop :=
  ∃ I : Finset (Fin 98), I.card = 33 ∧
    (∀ v ∈ I, ∀ w ∈ I, v ≠ w → Disjoint (star v) (star w)) ∧ ∀ v ∈ I, Disjoint (star v) S

theorem Good.mono {S T : Finset (Fin 245)} (h : S ⊆ T) : Good T → Good S := by
  rintro ⟨I, hc, hd, ha⟩
  exact ⟨I, hc, hd, fun v hv => (ha v hv).mono_right h⟩

namespace Cover

theorem inc_ne_zero (v : Fin 98) : inc v ≠ 0 := by
  intro h
  have := (testBit_inc v (E v 0)).2 ⟨0, rfl⟩
  rw [h, Nat.zero_testBit] at this
  exact Bool.false_ne_true this

theorem and_eq_zero_iff {x y : Nat} : x &&& y = 0 ↔ ∀ i, ¬(x.testBit i = true ∧ y.testBit i = true) := by
  constructor
  · intro h i hi
    have := congrArg (fun n => n.testBit i) h
    simp [Nat.testBit_and, hi.1, hi.2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_contra hc
    push Not at hc
    exact h i ⟨by simpa using hc.1, by simpa using hc.2⟩

theorem accStars_spec : ∀ (l : List Nat) (acc0 acc : Nat), accStars l acc0 = some acc →
    (∀ v ∈ l, v < 98) ∧ l.Pairwise (fun v w => inc v &&& inc w = 0) ∧
      (∀ v ∈ l, acc0 &&& inc v = 0) ∧
      ∀ e, (acc0.testBit e = true ∨ ∃ v ∈ l, (inc v).testBit e = true) → acc.testBit e = true
  | [], acc0, acc, h => by
    simp only [accStars, Option.some.injEq] at h
    subst h
    simp
  | v :: l, acc0, acc, h => by
    simp only [accStars] at h
    split_ifs at h with hv
    obtain ⟨h1, h2, h3, h4⟩ := accStars_spec l _ acc h
    have hsplit : ∀ w, (acc0 ||| inc v) &&& inc w = 0 → acc0 &&& inc w = 0 ∧ inc v &&& inc w = 0 := by
      intro w hw
      rw [and_eq_zero_iff] at hw
      rw [and_eq_zero_iff, and_eq_zero_iff]
      exact ⟨fun i hi => hw i ⟨by simp [Nat.testBit_or, hi.1], hi.2⟩,
        fun i hi => hw i ⟨by simp [Nat.testBit_or, hi.1], hi.2⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hv.1
      · exact h1 w hw
    · exact List.Pairwise.cons (fun w hw => (hsplit w (h3 w hw)).2) h2
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hv.2
      · exact (hsplit w (h3 w hw)).1
    · rintro e (he | ⟨w, hw, hwe⟩)
      · exact h4 e (Or.inl (by simp [Nat.testBit_or, he]))
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact h4 e (Or.inl (by simp [Nat.testBit_or, hwe]))
        · exact h4 e (Or.inr ⟨w, hw, hwe⟩)

/-- A member with a nonzero avoid mask gives 33 disjoint hyperedges avoiding every label
of the mask. -/
theorem avoidOf_spec {l : List Nat} (h : avoidOf l ≠ 0) :
    ∃ I : Finset (Fin 98), I.card = 33 ∧
      (∀ v ∈ I, ∀ w ∈ I, v ≠ w → Disjoint (star v) (star w)) ∧
      ∀ e : Fin 245, (avoidOf l).testBit e = true → ∀ v ∈ I, e ∉ star v := by
  unfold avoidOf at h ⊢
  split_ifs at h ⊢ with hlen
  swap; · exact absurd rfl h
  rcases hacc : accStars l 0 with _ | acc
  · simp [hacc] at h
  simp only [hacc] at h ⊢
  obtain ⟨hlt, hpw, -, hbits⟩ := accStars_spec l 0 acc hacc
  have hnd : l.Nodup := by
    refine hpw.imp_of_mem fun {v w} hv _ hvw hEq => ?_
    subst hEq
    rw [Nat.and_self] at hvw
    exact inc_ne_zero ⟨v, hlt v hv⟩ hvw
  refine ⟨Finset.univ.filter (fun v : Fin 98 => (v : Nat) ∈ l), ?_, ?_, ?_⟩
  · have hmap : (Finset.univ.filter (fun v : Fin 98 => (v : Nat) ∈ l)).map Fin.valEmbedding
        = l.toFinset := by
      ext n
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, List.mem_toFinset]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hn; exact ⟨⟨n, hlt n hn⟩, hn, rfl⟩
    rw [← Finset.card_map, hmap, List.toFinset_card_of_nodup hnd, hlen]
  · intro v hv w hw hvw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
    rw [Finset.disjoint_left]
    intro e hev hew
    have hne : (v : Nat) ≠ w := fun h => hvw (Fin.ext h)
    have hz : inc v &&& inc w = 0 :=
      hpw.forall (fun a b h => by rw [Nat.land_comm]; exact h) hv hw hne
    exact (and_eq_zero_iff.1 hz e) ⟨(testBit_inc_iff_mem v e).2 hev, (testBit_inc_iff_mem w e).2 hew⟩
  · intro e he v hv hev
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hacc := hbits e (Or.inr ⟨v, hv, (testBit_inc_iff_mem v e).2 hev⟩)
    rw [Nat.testBit_xor, hacc, FULL, Nat.testBit_two_pow_sub_one] at he
    simp [e.isLt] at he

theorem foldl_union_spec (e x : Nat) : ∀ (avs : List Nat) (acc : Nat),
    (avs.foldl (fun acc av => if av.testBit e then acc ||| av else acc) acc).testBit x = true →
      acc.testBit x = true ∨ ∃ av ∈ avs, av.testBit e = true ∧ av.testBit x = true
  | [], acc, h => Or.inl h
  | av :: avs, acc, h => by
    rw [List.foldl_cons] at h
    rcases foldl_union_spec e x avs _ h with h | ⟨b, hb, hb'⟩
    · split_ifs at h with he
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨av, List.mem_cons_self .., he, h⟩
      · exact Or.inl h
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- **Soundness of one covering certificate.** -/
theorem coverOK_sound {a r n D : Nat} (h : coverOK a r n D = true) (ha : a < 245) (hr : r < 245)
    (e2 e3 : Fin 245) : Good {⟨a, ha⟩, ⟨r, hr⟩, e2, e3} := by
  unfold coverOK coverCheck at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hall, hcov⟩ := h
  set avs := (decodeN 231 n D).map fun c => avoidOf (decodeN 7 33 c)
  have hU : unionAt avs e2 = FULL := by
    simpa using hcov e2 (List.mem_range.2 e2.isLt)
  have hF : (unionAt avs e2).testBit e3 = true := by
    rw [hU, FULL, Nat.testBit_two_pow_sub_one]; simp [e3.isLt]
  rcases foldl_union_spec e2 e3 avs 0 hF with h0 | ⟨av, hav, h2, h3⟩
  · simp at h0
  have har := hall av hav
  rw [Bool.and_eq_true] at har
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hav
  have hne : avoidOf (decodeN 7 33 c) ≠ 0 := by
    intro h0; rw [h0, Nat.zero_testBit] at h2; exact Bool.false_ne_true h2
  obtain ⟨I, hcard, hdisj, havoid⟩ := avoidOf_spec hne
  refine ⟨I, hcard, hdisj, fun v hv => ?_⟩
  rw [Finset.disjoint_right]
  intro e he hev
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact havoid _ har.1 v hv hev
  · exact havoid _ har.2 v hv hev
  · exact havoid _ h2 v hv hev
  · exact havoid _ h3 v hv hev

end Cover
end Lovasz5
