import Desingularization.SemistableReduction.KnudsenMumfordWaterman.TwoChainSystems

namespace Desingularization.SemistableReduction.RationalConeComplexes.IntegralCombinations

variable {β ι : Type*} [DecidableEq β] {P0 P1 : Finset β} {f : β → ι → ℚ}

theorem constantOn_iff_apply_eq {P : Finset β} {m T : β} (hm : ∀ q ∈ P, PointwiseLe f m q) (hT : ∀ q ∈ P, PointwiseLe f q T) (hmP : m ∈ P)
    (hTP : T ∈ P) (t : ι) : ConstantOn P f t ↔ f T t = f m t := by
  constructor
  · intro h; exact h T hTP m hmP
  · intro h q hq q' hq'
    have := hm q hq t; have := hT q hq t; have := hm q' hq' t; have := hT q' hq' t
    linarith

theorem apply_sub_least_eq_zero_or_one {P : Finset β} {m T : β} (hch : ∀ q ∈ P, ∀ q' ∈ P, StepAtMostOne f q q' ∨ StepAtMostOne f q' q)
    (hfi : ∀ q ∈ P, ∀ s, f q s ∈ intSubring) (hm : ∀ q ∈ P, PointwiseLe f m q) (hmP : m ∈ P) (hTP : T ∈ P) (s : ι) :
    f T s - f m s = 0 ∨ f T s - f m s = 1 := by
  have hc := stepAtMostOne_of_pointwiseLe hch hmP hTP (hm T hTP) s
  exact eq_zero_or_one_of_mem_intSubring (sub_mem (hfi T hTP s) (hfi m hmP s)) (by linarith [hc.1]) (by linarith [hc.2])

theorem TwoChainSystem.exists_constantOn_xor_of_one_lt_card (h : TwoChainSystem P0 P1 f) (h2 : 1 < P0.card) :
    ∃ t, (¬ ConstantOn P0 f t ∧ ConstantOn P1 f t) ∨ (ConstantOn P0 f t ∧ ¬ ConstantOn P1 f t) := by
  have hne0 : P0.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨m0, hm0P, hm0⟩ := exists_pointwiseLe_least h.ch0 hne0
  obtain ⟨T0, hT0P, hT0⟩ := exists_pointwiseLe_greatest h.ch0 hne0
  have hfi0 : ∀ q ∈ P0, ∀ s, f q s ∈ intSubring := fun q hq s => h.fint q (Finset.mem_union_left _ hq) s
  have hfi1 : ∀ q ∈ P1, ∀ s, f q s ∈ intSubring := fun q hq s => h.fint q (Finset.mem_union_right _ hq) s
  have hTm : T0 ≠ m0 := by
    obtain ⟨q, hq, hqm⟩ := Finset.exists_mem_ne h2 m0
    intro heq
    exact h.false_of_ne_of_values_eq hq hm0P hqm (fun s => le_antisymm (by have := hT0 q hq s; rwa [heq] at this) (hm0 q hq s))
  by_contra H
  have key : ∀ t, (ConstantOn P0 f t ↔ ConstantOn P1 f t) := fun t => by
    by_contra hc; exact H ⟨t, by tauto⟩
  rcases P1.eq_empty_or_nonempty with h1e | hne1
  · apply h.false_of_ne_of_values_eq hT0P hm0P hTm
    intro s
    have : ConstantOn P1 f s := by rw [h1e]; intro q hq; simp at hq
    exact (constantOn_iff_apply_eq hm0 hT0 hm0P hT0P s).1 ((key s).2 this)
  · obtain ⟨m1, hm1P, hm1⟩ := exists_pointwiseLe_least h.ch1 hne1
    obtain ⟨T1, hT1P, hT1⟩ := exists_pointwiseLe_greatest h.ch1 hne1
    have heq : ∀ s, f T0 s - f m0 s = f T1 s - f m1 s := by
      intro s
      have k := key s
      rw [constantOn_iff_apply_eq hm0 hT0 hm0P hT0P, constantOn_iff_apply_eq hm1 hT1 hm1P hT1P] at k
      by_cases hc : f T0 s = f m0 s
      · have := k.1 hc; linarith
      · have hc' : f T1 s ≠ f m1 s := fun h' => hc (k.2 h')
        rcases apply_sub_least_eq_zero_or_one h.ch0 hfi0 hm0 hm0P hT0P s with a | a
        · exact absurd (by linarith : f T0 s = f m0 s) hc
        rcases apply_sub_least_eq_zero_or_one h.ch1 hfi1 hm1 hm1P hT1P s with b | b
        · exact absurd (by linarith : f T1 s = f m1 s) hc'
        linarith
    have a1 : T0 ∉ P1 := Finset.disjoint_left.1 h.disj hT0P
    have a2 : m0 ∉ P1 := Finset.disjoint_left.1 h.disj hm0P
    have a3 : T1 ∉ P0 := Finset.disjoint_right.1 h.disj hT1P
    have a4 : m1 ∉ P0 := Finset.disjoint_right.1 h.disj hm1P
    have b1 : T0 ≠ T1 := fun hh => a3 (hh ▸ hT0P)
    have b2 : T0 ≠ m1 := fun hh => a4 (hh ▸ hT0P)
    have := h.inj (fun x => (if x = T0 then 1 else 0) - (if x = m0 then 1 else 0) -
        ((if x = T1 then (1 : ℚ) else 0) - (if x = m1 then 1 else 0)))
      (by simp [Finset.sum_sub_distrib, hT0P, hm0P, a3, a4])
      (by simp [Finset.sum_sub_distrib, hT1P, hm1P, a1, a2])
      (fun s => by
        simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          hT0P, hm0P, hT1P, hm1P, a1, a2, a3, a4, if_true, if_false]
        linarith [heq s])
      T0 (Finset.mem_union_left _ hT0P)
    simp [hTm, b1, b2] at this

def mergeValues (U : Finset β) (f : β → ι → ℚ) (a b : β) : β → ι → ℚ :=
  fun q s => if q ∈ U then f q s - (f a s - f b s) else f q s

def mergeCoeff (c : β → ℚ) (a b : β) : β → ℚ := fun q => if q = b then c b + c a else c q

theorem sum_erase_mergeCoeff_eq_sum (c : β → ℚ) {a b : β} (ha : a ∈ P0) (hb : b ∈ P0) (hab : a ≠ b) :
    ∑ q ∈ P0.erase a, mergeCoeff c a b q = ∑ q ∈ P0, c q := by
  rw [← Finset.add_sum_erase P0 c ha]
  have hb' : b ∈ P0.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  rw [Finset.sum_congr rfl (g := fun q => c q + if q = b then c a else 0) (fun q _ => by
    unfold mergeCoeff; split_ifs with h1 <;> simp [h1])]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hb']
  ring

theorem sum_mergeCoeff_eq_sum_of_not_mem (c : β → ℚ) {a b : β} (hb : b ∉ P1) : ∑ q ∈ P1, mergeCoeff c a b q = ∑ q ∈ P1, c q :=
  Finset.sum_congr rfl fun q hq => by
    unfold mergeCoeff; rw [if_neg (fun (hh : q = b) => hb (hh ▸ hq))]

theorem sum_mergeCoeff_mul_mergeValues_eq (c : β → ℚ) {U : Finset β} {a b : β} (haU : a ∈ U) (hU : U ⊆ P0) (hb : b ∈ P0) (hbU : b ∉ U)
    (hab : a ≠ b) (hd : Disjoint P0 P1) (s : ι) :
    ∑ q ∈ P0.erase a, mergeCoeff c a b q * mergeValues U f a b q s + ∑ q ∈ P1, mergeCoeff c a b q * mergeValues U f a b q s =
      ∑ q ∈ P0, c q * f q s + ∑ q ∈ P1, c q * f q s - (∑ q ∈ U, c q) * (f a s - f b s) := by
  have ha : a ∈ P0 := hU haU
  have e1 : ∑ q ∈ P1, mergeCoeff c a b q * mergeValues U f a b q s = ∑ q ∈ P1, c q * f q s :=
    Finset.sum_congr rfl fun q hq => by
      have h1 : q ∉ U := fun hh => Finset.disjoint_left.1 hd (hU hh) hq
      have h2 : q ≠ b := fun hh => Finset.disjoint_left.1 hd hb (hh ▸ hq)
      unfold mergeCoeff mergeValues; rw [if_neg h2, if_neg h1]
  have e2 : ∑ q ∈ P0.erase a, mergeCoeff c a b q * mergeValues U f a b q s =
      ∑ q ∈ P0.erase a, (c q * f q s + ((if q = b then c a * f b s else 0) -
        (if q ∈ U then c q * (f a s - f b s) else 0))) :=
    Finset.sum_congr rfl fun q _ => by
      unfold mergeCoeff mergeValues
      by_cases h1 : q = b
      · subst h1; rw [if_pos rfl, if_neg hbU, if_pos rfl, if_neg hbU]; ring
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : q ∈ U
        · rw [if_pos h2, if_pos h2]; ring
        · rw [if_neg h2, if_neg h2]; ring
  have hb' : b ∈ P0.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have e3 : (P0.erase a) ∩ U = U.erase a := by
    ext q; simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hU h2⟩, h2⟩
  rw [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hb',
    Finset.sum_ite_mem, e3, Finset.sum_erase_eq_sub ha, Finset.sum_erase_eq_sub haU, Finset.sum_mul]
  ring

end Desingularization.SemistableReduction.RationalConeComplexes.IntegralCombinations
