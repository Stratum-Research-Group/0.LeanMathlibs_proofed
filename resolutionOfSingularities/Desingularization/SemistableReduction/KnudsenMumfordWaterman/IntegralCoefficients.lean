import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MergeCoefficients

namespace Desingularization.SemistableReduction.RationalConeComplexes.IntegralCombinations

variable {β ι : Type*} [DecidableEq β] {P0 P1 : Finset β} {f : β → ι → ℚ}

def CoeffsIntegralOfIntegralSums (P0 P1 : Finset β) (f : β → ι → ℚ) : Prop :=
  ∀ c : β → ℚ, ∑ q ∈ P0, c q ∈ intSubring → ∑ q ∈ P1, c q ∈ intSubring →
    (∀ s, ∑ q ∈ P0, c q * f q s + ∑ q ∈ P1, c q * f q s ∈ intSubring) → ∀ q ∈ P0 ∪ P1, c q ∈ intSubring

theorem TwoChainSystem.coeffsIntegralOfIntegralSums_of_erase (h : TwoChainSystem P0 P1 f) {t : ι} (ht0 : ¬ ConstantOn P0 f t) (ht1 : ConstantOn P1 f t)
    (IH : ∀ a ∈ P0, ∀ f' : β → ι → ℚ, TwoChainSystem (P0.erase a) P1 f' → CoeffsIntegralOfIntegralSums (P0.erase a) P1 f') :
    CoeffsIntegralOfIntegralSums P0 P1 f := by
  intro c hc0 hc1 hcs
  have hne0 : P0.Nonempty := by
    rcases P0.eq_empty_or_nonempty with hh | hh
    · exact absurd (by rw [hh]; intro q hq; simp at hq) ht0
    · exact hh
  obtain ⟨m0, hm0P, hm0⟩ := exists_pointwiseLe_least h.ch0 hne0
  have hfi : ∀ q ∈ P0, ∀ s, f q s ∈ intSubring := fun q hq s => h.fint q (Finset.mem_union_left _ hq) s
  have hfi1 : ∀ q ∈ P1, ∀ s, f q s ∈ intSubring := fun q hq s => h.fint q (Finset.mem_union_right _ hq) s
  set U := P0.filter (fun q => ¬ f q t = f m0 t) with hUdef
  set Lw := P0.filter (fun q => f q t = f m0 t) with hLdef
  have hUne : U.Nonempty := by
    by_contra hh
    apply ht0
    intro q hq q' hq'
    have e1 : f q t = f m0 t := by
      by_contra hq1; exact hh ⟨q, Finset.mem_filter.2 ⟨hq, hq1⟩⟩
    have e2 : f q' t = f m0 t := by
      by_contra hq1; exact hh ⟨q', Finset.mem_filter.2 ⟨hq', hq1⟩⟩
    rw [e1, e2]
  have hU1 : ∀ q ∈ U, f q t = f m0 t + 1 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hc := stepAtMostOne_of_pointwiseLe h.ch0 hm0P hq.1 (hm0 q hq.1) t
    rcases eq_zero_or_one_of_mem_intSubring (sub_mem (hfi q hq.1 t) (hfi m0 hm0P t)) (by linarith [hc.1]) (by linarith [hc.2]) with e | e
    · exact absurd (by linarith) hq.2
    · linarith
  have hUP : U ⊆ P0 := Finset.filter_subset _ _
  have hLwSubset : Lw ⊆ P0 := Finset.filter_subset _ _
  have hm0L : m0 ∈ Lw := Finset.mem_filter.2 ⟨hm0P, rfl⟩
  have hLU : ∀ q ∈ Lw, ∀ q' ∈ U, StepAtMostOne f q q' := by
    intro q hq q' hq'
    have e := hU1 q' hq'
    have e2 := (Finset.mem_filter.1 hq).2
    rcases h.ch0 q (hLwSubset hq) q' (hUP hq') with h1 | h1
    · exact h1
    · have := (h1 t).1; linarith
  obtain ⟨a, haU, haU'⟩ := exists_pointwiseLe_least (fun q hq q' hq' => h.ch0 q (hUP hq) q' (hUP hq')) hUne
  obtain ⟨b, hbL, hbL'⟩ := exists_pointwiseLe_greatest (fun q hq q' hq' => h.ch0 q (hLwSubset hq) q' (hLwSubset hq')) ⟨m0, hm0L⟩
  have haP := hUP haU
  have hbP := hLwSubset hbL
  have hbU : b ∉ U := fun hh => (Finset.mem_filter.1 hh).2 (Finset.mem_filter.1 hbL).2
  have hab : a ≠ b := fun hh => hbU (hh ▸ haU)
  have hP1U : ∀ q ∈ P1, q ∉ U := fun q hq hqU => Finset.disjoint_left.1 h.disj (hUP hqU) hq
  have hnotU : ∀ q ∈ P0, q ∉ U → q ∈ Lw := fun q hq hqU =>
    Finset.mem_filter.2 ⟨hq, by by_contra hh; exact hqU (Finset.mem_filter.2 ⟨hq, hh⟩)⟩
  have hba : ∀ s, f b s ≤ f a s := fun s => ((hLU b hbL a haU) s).1
  have hsU : ∑ q ∈ U, c q ∈ intSubring := by
    have e1 : ∑ q ∈ P0, c q * f q t = (∑ q ∈ P0, c q) * f m0 t + ∑ q ∈ U, c q := by
      rw [← Finset.sum_filter_add_sum_filter_not P0 (fun q => f q t = f m0 t),
        ← Finset.sum_filter_add_sum_filter_not P0 (fun q => f q t = f m0 t) c]
      rw [← hUdef, ← hLdef]
      have k1 : ∑ q ∈ Lw, c q * f q t = (∑ q ∈ Lw, c q) * f m0 t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]
      have k2 : ∑ q ∈ U, c q * f q t = (∑ q ∈ U, c q) * f m0 t + ∑ q ∈ U, c q := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q hq => by rw [hU1 q hq]; ring
      rw [k1, k2]
      ring
    have e2 := sum_mul_mem_intSubring_of_constantOn ht1 hc1 (fun q hq => hfi1 q hq t)
    have e3 : ∑ q ∈ U, c q = (∑ q ∈ P0, c q * f q t + ∑ q ∈ P1, c q * f q t) -
        ∑ q ∈ P1, c q * f q t - (∑ q ∈ P0, c q) * f m0 t := by rw [e1]; ring
    rw [e3]
    exact sub_mem (sub_mem (hcs t) e2) (mul_mem hc0 (hfi m0 hm0P t))
  have hf1 : ∀ q ∈ P1, ∀ s, mergeValues U f a b q s = f q s := fun q hq s => by
    unfold mergeValues; rw [if_neg (hP1U q hq)]
  have hP0e : ∀ q ∈ P0.erase a, q ∈ P0 := fun q hq => (Finset.mem_erase.1 hq).2
  have hS : TwoChainSystem (P0.erase a) P1 (mergeValues U f a b) := by
    refine ⟨Finset.disjoint_of_subset_left (Finset.erase_subset _ _) h.disj, ?_, ?_, ?_, ?_⟩
    · intro q hq q' hq'
      have hq0 := hP0e q hq
      have hq0' := hP0e q' hq'
      by_cases hqU : q ∈ U <;> by_cases hq'U : q' ∈ U
      · rcases h.ch0 q hq0 q' hq0' with h1 | h1
        · left; intro s; unfold mergeValues; rw [if_pos hqU, if_pos hq'U]; constructor <;> linarith [h1 s]
        · right; intro s; unfold mergeValues; rw [if_pos hqU, if_pos hq'U]; constructor <;> linarith [h1 s]
      · right; intro s; unfold mergeValues; rw [if_pos hqU, if_neg hq'U]
        have k1 := hLU q' (hnotU q' hq0' hq'U) q hqU s
        have k2 := hbL' q' (hnotU q' hq0' hq'U) s
        have k3 := haU' q hqU s
        have k4 := hba s
        constructor <;> linarith [k1.1, k1.2]
      · left; intro s; unfold mergeValues; rw [if_neg hqU, if_pos hq'U]
        have k1 := hLU q (hnotU q hq0 hqU) q' hq'U s
        have k2 := hbL' q (hnotU q hq0 hqU) s
        have k3 := haU' q' hq'U s
        have k4 := hba s
        constructor <;> linarith [k1.1, k1.2]
      · rcases h.ch0 q hq0 q' hq0' with h1 | h1
        · left; intro s; unfold mergeValues; rw [if_neg hqU, if_neg hq'U]; exact h1 s
        · right; intro s; unfold mergeValues; rw [if_neg hqU, if_neg hq'U]; exact h1 s
    · intro q hq q' hq'
      rcases h.ch1 q hq q' hq' with h1 | h1
      · left; intro s; rw [hf1 q hq, hf1 q' hq']; exact h1 s
      · right; intro s; rw [hf1 q hq, hf1 q' hq']; exact h1 s
    · intro q hq s
      rcases Finset.mem_union.1 hq with hq | hq
      · unfold mergeValues
        split_ifs
        · exact sub_mem (hfi q (hP0e q hq) s) (sub_mem (hfi a haP s) (hfi b hbP s))
        · exact hfi q (hP0e q hq) s
      · rw [hf1 q hq]; exact hfi1 q hq s
    · intro d' hd0 hd1 hds
      set σ := ∑ q ∈ U.erase a, d' q with hσ
      set d : β → ℚ := fun q => if q = a then -σ else if q = b then d' b + σ else d' q with hd
      have hdd : ∀ q ∈ P0.erase a ∪ P1, mergeCoeff d a b q = d' q := by
        intro q hq
        have hqa : q ≠ a := by
          rcases Finset.mem_union.1 hq with hq | hq
          · exact (Finset.mem_erase.1 hq).1
          · exact fun hh => hP1U q hq (hh ▸ haU)
        unfold mergeCoeff
        by_cases hqb : q = b
        · subst hqb; simp only [hd, if_neg hqa, if_true, if_pos rfl]; ring
        · simp only [hd, if_neg hqb, if_neg hqa]
      have hdU : ∑ q ∈ U, d q = 0 := by
        rw [← Finset.add_sum_erase U d haU]
        have : ∑ q ∈ U.erase a, d q = σ := Finset.sum_congr rfl fun q hq => by
          have h1 := (Finset.mem_erase.1 hq).1
          have h2 : q ≠ b := fun hh => hbU (hh ▸ (Finset.mem_erase.1 hq).2)
          simp only [hd, if_neg h1, if_neg h2]
        rw [this]; simp only [hd, if_pos rfl]; ring
      have hsum0 : ∑ q ∈ P0.erase a, mergeCoeff d a b q = ∑ q ∈ P0.erase a, d' q :=
        Finset.sum_congr rfl fun q hq => hdd q (Finset.mem_union_left _ hq)
      have hsum1 : ∑ q ∈ P1, mergeCoeff d a b q = ∑ q ∈ P1, d' q :=
        Finset.sum_congr rfl fun q hq => hdd q (Finset.mem_union_right _ hq)
      have hz := h.inj d
        (by rw [← sum_erase_mergeCoeff_eq_sum d haP hbP hab, hsum0, hd0])
        (by rw [← sum_mergeCoeff_eq_sum_of_not_mem d (fun hh => Finset.disjoint_left.1 h.disj hbP hh), hsum1, hd1])
        (fun s => by
          have e := sum_mergeCoeff_mul_mergeValues_eq (f := f) d haU hUP hbP hbU hab h.disj s
          have e0 : ∑ q ∈ P0.erase a, mergeCoeff d a b q * mergeValues U f a b q s =
              ∑ q ∈ P0.erase a, d' q * mergeValues U f a b q s :=
            Finset.sum_congr rfl fun q hq => by rw [hdd q (Finset.mem_union_left _ hq)]
          have e1 : ∑ q ∈ P1, mergeCoeff d a b q * mergeValues U f a b q s = ∑ q ∈ P1, d' q * mergeValues U f a b q s :=
            Finset.sum_congr rfl fun q hq => by rw [hdd q (Finset.mem_union_right _ hq)]
          rw [e0, e1, hds s, hdU] at e
          linarith)
      intro q hq
      rw [← hdd q hq]
      unfold mergeCoeff
      have hq' : q ∈ P0 ∪ P1 := by
        rcases Finset.mem_union.1 hq with hq | hq
        · exact Finset.mem_union_left _ (hP0e q hq)
        · exact Finset.mem_union_right _ hq
      split_ifs
      · rw [hz b (Finset.mem_union_left _ hbP), hz a (Finset.mem_union_left _ haP)]; ring
      · exact hz q hq'
  have hc' := IH a haP _ hS (mergeCoeff c a b)
    (by rw [sum_erase_mergeCoeff_eq_sum c haP hbP hab]; exact hc0)
    (by rw [sum_mergeCoeff_eq_sum_of_not_mem c (fun hh => Finset.disjoint_left.1 h.disj hbP hh)]; exact hc1)
    (fun s => by
      rw [sum_mergeCoeff_mul_mergeValues_eq (f := f) c haU hUP hbP hbU hab h.disj s]
      exact sub_mem (hcs s) (mul_mem hsU (sub_mem (hfi a haP s) (hfi b hbP s))))
  have hca : c a ∈ intSubring := by
    have e : ∑ q ∈ U, c q = c a + ∑ q ∈ U.erase a, mergeCoeff c a b q := by
      rw [← Finset.add_sum_erase U c haU]
      congr 1
      exact Finset.sum_congr rfl fun q hq => by
        have h2 : q ≠ b := fun hh => hbU (hh ▸ (Finset.mem_erase.1 hq).2)
        unfold mergeCoeff; rw [if_neg h2]
    have : c a = ∑ q ∈ U, c q - ∑ q ∈ U.erase a, mergeCoeff c a b q := by rw [e]; ring
    rw [this]
    refine sub_mem hsU (sum_mem fun q hq => hc' q (Finset.mem_union_left _ ?_))
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hq).1, hUP (Finset.mem_erase.1 hq).2⟩
  intro q hq
  by_cases hqa : q = a
  · rw [hqa]; exact hca
  have hq2 : q ∈ P0.erase a ∪ P1 := by
    rcases Finset.mem_union.1 hq with hq | hq
    · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hqa, hq⟩)
    · exact Finset.mem_union_right _ hq
  have := hc' q hq2
  unfold mergeCoeff at this
  by_cases hqb : q = b
  · rw [if_pos hqb] at this
    rw [hqb]
    have e : c b = (c b + c a) - c a := by ring
    rw [e]; exact sub_mem this hca
  · rwa [if_neg hqb] at this

theorem TwoChainSystem.coeffsIntegralOfIntegralSums_of_card_eq : ∀ (n : ℕ) (P0 P1 : Finset β) (f : β → ι → ℚ), P0.card + P1.card = n → TwoChainSystem P0 P1 f →
    CoeffsIntegralOfIntegralSums P0 P1 f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P0 P1 f hn h
  by_cases h2 : 1 < P0.card ∨ 1 < P1.card
  · have ht : ∃ t, (¬ ConstantOn P0 f t ∧ ConstantOn P1 f t) ∨ (ConstantOn P0 f t ∧ ¬ ConstantOn P1 f t) := by
      rcases h2 with h2 | h2
      · exact h.exists_constantOn_xor_of_one_lt_card h2
      · obtain ⟨t, ht⟩ := h.symm.exists_constantOn_xor_of_one_lt_card h2
        exact ⟨t, by tauto⟩
    obtain ⟨t, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := ht
    · exact h.coeffsIntegralOfIntegralSums_of_erase h0 h1 (fun a ha f' hS => ih _ (by
        rw [← hn, Finset.card_erase_of_mem ha]; have := Finset.card_pos.2 ⟨a, ha⟩; omega) _ _ f' rfl hS)
    · have := h.symm.coeffsIntegralOfIntegralSums_of_erase h1 h0 (fun a ha f' hS => ih _ (by
        rw [← hn, Finset.card_erase_of_mem ha]; have := Finset.card_pos.2 ⟨a, ha⟩; omega) _ _ f' rfl hS)
      intro c hc0 hc1 hcs q hq
      exact this c hc1 hc0 (fun s => by rw [add_comm]; exact hcs s) q (by rw [Finset.union_comm]; exact hq)
  · simp only [not_or, not_lt] at h2
    intro c hc0 hc1 hcs q hq
    have one : ∀ P : Finset β, P.card ≤ 1 → q ∈ P → ∑ x ∈ P, c x = c q := fun P hP hqP =>
      Finset.sum_eq_single q (fun x hx hne => absurd (Finset.card_le_one.1 hP x hx q hqP) hne)
        (fun hh => absurd hqP hh)
    rcases Finset.mem_union.1 hq with hq | hq
    · rw [← one P0 h2.1 hq]; exact hc0
    · rw [← one P1 h2.2 hq]; exact hc1

theorem TwoChainSystem.coeffsIntegralOfIntegralSums (h : TwoChainSystem P0 P1 f) : CoeffsIntegralOfIntegralSums P0 P1 f := TwoChainSystem.coeffsIntegralOfIntegralSums_of_card_eq _ P0 P1 f rfl h

end Desingularization.SemistableReduction.RationalConeComplexes.IntegralCombinations
