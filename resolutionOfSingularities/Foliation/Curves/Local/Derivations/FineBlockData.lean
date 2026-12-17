import Foliation.Curves.Local.Derivations.HenselisedBlockRing

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

def EventuallyFine (K : IntermediateField k Ω) (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω)
    (P : BlockData Ω q → Prop) : Prop :=
  ∃ g0 : ℝ, 0 < g0 ∧ ∃ rho0 : ℝ, ∀ d : BlockData Ω q, IsBlockData K L y d → IsFineForThresholds L y d g0 rho0 → P d

section EvFine
variable {L : IntermediateField k Ω} {q : ℕ} {y : Fin q → Ω}

theorem IsFineForThresholds.of_le_of_le {d : BlockData Ω q} {g0 rho0 g0' rho0' : ℝ} (h : IsFineForThresholds L y d g0 rho0)
    (hg : g0 ≤ g0') (hr : rho0' ≤ rho0) : IsFineForThresholds L y d g0' rho0' := by
  intro t
  exact ⟨fun hb => lt_of_lt_of_le ((h t).1 hb) (EReal.coe_le_coe_iff.mpr hg),
    fun hb => lt_of_le_of_lt hr ((h t).2 hb)⟩

theorem EventuallyFine.of_forall {P : BlockData Ω q → Prop} (h : ∀ d, IsBlockData K L y d → P d) :
    EventuallyFine K L y P := by
  exact ⟨1, one_pos, 0, fun d hd _ => h d hd⟩

theorem EventuallyFine.and {P Q : BlockData Ω q → Prop} (h1 : EventuallyFine K L y P) (h2 : EventuallyFine K L y Q) :
    EventuallyFine K L y (fun d => P d ∧ Q d) := by
  obtain ⟨g1, hg1, r1, h1⟩ := h1
  obtain ⟨g2, hg2, r2, h2⟩ := h2
  exact ⟨min g1 g2, lt_min hg1 hg2, max r1 r2, fun d hd hf =>
    ⟨h1 d hd (hf.of_le_of_le (min_le_left _ _) (le_max_left _ _)),
      h2 d hd (hf.of_le_of_le (min_le_right _ _) (le_max_right _ _))⟩⟩

theorem EventuallyFine.mono {P Q : BlockData Ω q → Prop} (h : EventuallyFine K L y P)
    (hPQ : ∀ d, IsBlockData K L y d → P d → Q d) : EventuallyFine K L y Q := by
  obtain ⟨g, hg, r, h⟩ := h
  exact ⟨g, hg, r, fun d hd hf => hPQ d hd (h d hd hf)⟩

theorem EventuallyFine.finset_forall {ι : Type*} (s : Finset ι) {P : ι → BlockData Ω q → Prop}
    (h : ∀ i ∈ s, EventuallyFine K L y (P i)) : EventuallyFine K L y (fun d => ∀ i ∈ s, P i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_forall fun d _ i hi => by simp at hi
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (h1.and h2).mono fun d _ hd i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hd.1
    · exact hd.2 i hi

theorem EventuallyFine.multiset_forall (s : Multiset Ω) {P : Ω → BlockData Ω q → Prop}
    (h : ∀ a ∈ s, EventuallyFine K L y (P a)) : EventuallyFine K L y (fun d => ∀ a ∈ s, P a d) := by
  induction s using Multiset.induction_on with
  | empty => exact of_forall fun d _ a ha => by simp at ha
  | cons a s ih =>
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine (h1.and h2).mono fun d _ hd b hb => ?_
    rcases Multiset.mem_cons.mp hb with rfl | hb
    · exact hd.1
    · exact hd.2 b hb

theorem eventuallyFine_lt_rho (t : Fin q) {τ : ℝ} (hτ : (τ : EReal) < breadth L (y t)) :
    EventuallyFine K L y (fun d => τ < d.radius t) := by
  by_cases hb : breadth L (y t) = ⊤
  · exact ⟨1, one_pos, τ, fun d _ hf => (hf t).2 hb⟩
  · have hbot : breadth L (y t) ≠ ⊥ := ne_bot_of_gt hτ
    set b' := (breadth L (y t)).toReal
    have hb' : breadth L (y t) = (b' : EReal) := (EReal.coe_toReal hb hbot).symm
    rw [hb'] at hτ
    have hτ' : τ < b' := EReal.coe_lt_coe_iff.mp hτ
    refine ⟨b' - τ, sub_pos.mpr hτ', 0, fun d _ hf => ?_⟩
    have h1 := (hf t).1 hb
    unfold BlockData.gap at h1
    rw [hb', ← EReal.coe_sub] at h1
    have := EReal.coe_lt_coe_iff.mp h1
    linarith

end EvFine

theorem eval_ne_zero_of_algebraicIndependent [IsUltrametricDist Ω] {L : IntermediateField k Ω} {q : ℕ}
    {y : Fin q → Ω} (hy : AlgebraicIndependent L y) (t : Fin q) {P : Polynomial Ω} (hP : P ≠ 0)
    (hc : ∀ i, P.coeff i ∈ relAlgClosureAdjoin L (y '' {s | s < t})) : P.eval (y t) ≠ 0 := by
  intro h0
  set N' := IntermediateField.adjoin k ((L : Set Ω) ∪ y '' {s | s < t}) with hN'
  have hY : y t ∈ relAlgClosure N' := by
    have := root_mem_relAlgClosure hP hc h0
    unfold relAlgClosureAdjoin at this
    rwa [relAlgClosure_relAlgClosure] at this
  have hint : IsIntegral N' (y t) := (mem_relAlgClosure_iff N' _).mp hY
  set E := IntermediateField.adjoin L (y '' {s | s < t})
  have heq : E.restrictScalars k = N' := IntermediateField.restrictScalars_adjoin k L _
  have htr : Transcendental E (y t) :=
    IntermediateField.transcendental_adjoin_iff.mpr (hy.transcendental_adjoin (by simp))
  apply htr
  obtain ⟨p, hpm, hp⟩ := hint
  set Q : Polynomial Ω := p.map (algebraMap N' Ω) with hQ
  have hQc : ∀ i, Q.coeff i ∈ Set.range (algebraMap E Ω) := by
    intro i
    have hmem : Q.coeff i ∈ N' := by
      rw [hQ, coeff_map]
      exact (p.coeff i).2
    rw [← heq, IntermediateField.mem_restrictScalars] at hmem
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨r, hr⟩ := (Polynomial.mem_lifts Q).mp ((Polynomial.lifts_iff_coeff_lifts Q).mpr hQc)
  have hQm : Q.Monic := hpm.map _
  refine ⟨r, ?_, ?_⟩
  · intro hr0
    rw [hr0, Polynomial.map_zero] at hr
    exact hQm.ne_zero hr.symm
  · rw [aeval_def, eval₂_eq_eval_map, hr, hQ, eval_map]
    exact hp

theorem polynomial_eval_mem_of_coeff_mem {A : Subalgebra k Ω} {P : Polynomial Ω} (hc : ∀ i, P.coeff i ∈ A)
    {x : Ω} (hx : x ∈ A) : P.eval x ∈ A := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hc i) (Subalgebra.pow_mem _ hx i)

theorem norm_root_le_one_of_monic [IsUltrametricDist Ω] {P : Polynomial Ω} (hm : P.Monic)
    (hc : ∀ i, ‖P.coeff i‖ ≤ 1) {β : Ω} (hβ : P.IsRoot β) : ‖β‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set n := P.natDegree with hn_def
  have hn : 0 < n := by
    by_contra h0
    have h00 : n = 0 := by omega
    rw [hn_def, Polynomial.Monic.natDegree_eq_zero hm] at h00
    rw [h00] at hβ
    simp at hβ
  have hev : P.eval β = 0 := hβ
  rw [eval_eq_sum_range, Finset.sum_range_succ, ← hn_def, hm.coeff_natDegree, one_mul] at hev
  have hsum : ‖∑ i ∈ Finset.range n, P.coeff i * β ^ i‖ ≤ ‖β‖ ^ (n - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by simp at hi; omega
    calc ‖P.coeff i‖ * ‖β‖ ^ i ≤ 1 * ‖β‖ ^ (n - 1) :=
          mul_le_mul (hc i) (pow_le_pow_right₀ hlt.le hi') (by positivity) zero_le_one
      _ = _ := one_mul _
  have e : β ^ n = - ∑ i ∈ Finset.range n, P.coeff i * β ^ i := by linear_combination hev
  have h2 : ‖β‖ ^ n ≤ ‖β‖ ^ (n - 1) := by rw [← norm_pow, e, norm_neg]; exact hsum
  have h3 : ‖β‖ ^ (n - 1) < ‖β‖ ^ n := pow_lt_pow_right₀ hlt (by omega)
  linarith

theorem norm_eval_sub_eval_le [IsUltrametricDist Ω] {P : Polynomial Ω} (hc : ∀ i, ‖P.coeff i‖ ≤ 1)
    {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖P.eval a - P.eval b‖ ≤ ‖a - b‖ := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  rw [← mul_sub, norm_mul]
  have : ‖a ^ i - b ^ i‖ ≤ ‖a - b‖ := by
    cases i with
    | zero => simp
    | succ j => simpa using norm_pow_succ_sub_pow_succ_le zero_le_one ha hb j
  calc _ ≤ 1 * ‖a - b‖ := mul_le_mul (hc i) this (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem exists_nsmul_addValReal_eq_of_frameFieldAlgClosure_le (hF : F.IsMonomialFrame) (hD : ValueGroupAndRankBounds K F) {F' : IntermediateField k Ω}
    (hF' : frameFieldAlgClosure F ≤ F') : ∀ a ∈ F', a ≠ 0 → ∀ n : ℕ, 0 < n →
      ∃ b ∈ F', b ≠ 0 ∧ (n : ℝ) * addValReal b = addValReal a := by
  intro a ha ha0 n hn
  have hv : addValReal a ∈ divisibleValueGroup K := hD.1 a ha0
  have hv' : addValReal a / n ∈ divisibleValueGroup K := by
    have := (divisibleValueGroup K).smul_mem ((n : ℚ)⁻¹) hv
    convert this using 1
    rw [Rat.smul_def]
    push_cast
    ring
  refine ⟨F.valuePow (addValReal a / n), hF' (xpow_mem_frameFieldAlgClosure hF hv'), hF.valuePow_ne_zero _ hv', ?_⟩
  rw [hF.addValReal_valuePow _ hv']
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem exists_norm_eval_lt_one_of_residueCoordAlgClosure_le [IsUltrametricDist Ω] [IsAlgClosed Ω] (hL1 : MonomialExpansionFacts K F)
    {F' : IntermediateField k Ω} (hF' : residueCoordAlgClosure F ≤ F') :
    ∀ P : Polynomial Ω, P.Monic → 0 < P.natDegree → (∀ i, P.coeff i ∈ normLeOneIn F') →
      ∃ b ∈ normLeOneIn F', ‖P.eval b‖ < 1 := by
  intro P hm hdeg hc
  have hc1 : ∀ i, ‖P.coeff i‖ ≤ 1 := fun i => (hc i).2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast hdeg.ne')
  have hβ1 := norm_root_le_one_of_monic hm hc1 hβ
  obtain ⟨c, hcκ, hcβ⟩ := hL1.2.1 β hβ1
  have hc_norm : ‖c‖ ≤ 1 := by
    by_cases h0 : c = 0
    · simp [h0]
    · exact (hL1.1 c hcκ h0).le
  refine ⟨c, ⟨hF' hcκ, hc_norm⟩, ?_⟩
  have := norm_eval_sub_eval_le hc1 hc_norm hβ1
  rw [hβ.eq_zero, sub_zero] at this
  calc ‖P.eval c‖ ≤ ‖c - β‖ := this
    _ = ‖β - c‖ := norm_sub_rev _ _
    _ < 1 := hcβ

theorem exists_eq_div_eval_of_mem_adjoin_insert {M : IntermediateField k Ω} {Y z : Ω}
    (hz : z ∈ IntermediateField.adjoin k ((M : Set Ω) ∪ {Y})) :
    ∃ P Q : Polynomial Ω, (∀ i, P.coeff i ∈ M) ∧ (∀ i, Q.coeff i ∈ M) ∧
      z = P.eval Y / Q.eval Y := by
  rw [← IntermediateField.restrictScalars_adjoin, IntermediateField.mem_restrictScalars] at hz
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff M z).mp hz
  refine ⟨r.map (algebraMap M Ω), s.map (algebraMap M Ω), fun i => ?_, fun i => ?_, ?_⟩
  · rw [coeff_map]; exact (r.coeff i).2
  · rw [coeff_map]; exact (s.coeff i).2
  · rw [hrs, eval_map_algebraMap, eval_map_algebraMap]

theorem addValReal_mul {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : addValReal (a * b) = addValReal a + addValReal b := by
  unfold addValReal
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  ring

theorem addValReal_inv (a : Ω) : addValReal a⁻¹ = - addValReal a := by
  unfold addValReal
  rw [norm_inv, Real.log_inv]

theorem norm_eq_exp_addValReal {a : Ω} (ha : a ≠ 0) : ‖a‖ = Real.exp (- addValReal a) := by
  unfold addValReal
  rw [neg_neg, Real.exp_log (norm_pos_iff.mpr ha)]

def IsMonomialTimesUnit (F : MonomialFrame K) (A : Subalgebra k Ω) (z : Ω) : Prop := z ≠ 0 ∧ F.valuePow (-addValReal z) * z ∈ A

theorem norm_xpow_neg_addValReal_mul_eq_one (hF : F.IsMonomialFrame) (hD : ValueGroupAndRankBounds K F) {z : Ω} (hz : z ≠ 0) :
    ‖F.valuePow (-addValReal z) * z‖ = 1 := by
  have hγ : -addValReal z ∈ divisibleValueGroup K := neg_mem (hD.1 z hz)
  rw [norm_mul, norm_xpow hF hγ, norm_eq_exp_addValReal hz, neg_neg, ← Real.exp_add]
  simp

theorem IsMonomialTimesUnit.one (hF : F.IsMonomialFrame) (A : Subalgebra k Ω) : IsMonomialTimesUnit F A 1 := by
  have : addValReal (1 : Ω) = 0 := by simp [addValReal]
  refine ⟨one_ne_zero, ?_⟩
  rw [this, neg_zero, xpow_zero hF, mul_one]
  exact one_mem A

theorem IsMonomialTimesUnit.mul (hF : F.IsMonomialFrame) (hD : ValueGroupAndRankBounds K F) {A : Subalgebra k Ω} {z z' : Ω}
    (h : IsMonomialTimesUnit F A z) (h' : IsMonomialTimesUnit F A z') : IsMonomialTimesUnit F A (z * z') := by
  refine ⟨mul_ne_zero h.1 h'.1, ?_⟩
  have hγ := neg_mem (hD.1 z h.1)
  have hγ' := neg_mem (hD.1 z' h'.1)
  have e : F.valuePow (-addValReal (z * z')) * (z * z') =
      (F.valuePow (-addValReal z) * z) * (F.valuePow (-addValReal z') * z') := by
    rw [addValReal_mul h.1 h'.1, neg_add, hF.valuePow_add _ hγ _ hγ']
    ring
  rw [e]
  exact mul_mem h.2 h'.2

theorem IsMonomialTimesUnit.inv (hF : F.IsMonomialFrame) (hD : ValueGroupAndRankBounds K F) {A : Subalgebra k Ω} (hA : IsDominatedLocalSubring A)
    {z : Ω} (h : IsMonomialTimesUnit F A z) : IsMonomialTimesUnit F A z⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  have hγ := neg_mem (hD.1 z h.1)
  have e : F.valuePow (-addValReal z⁻¹) * z⁻¹ = (F.valuePow (-addValReal z) * z)⁻¹ := by
    rw [addValReal_inv, neg_neg, mul_inv, ← xpow_neg hF hγ, neg_neg]
  rw [e]
  exact hA.2 _ h.2 (norm_xpow_neg_addValReal_mul_eq_one hF hD h.1)

theorem IsMonomialTimesUnit.mem_of_norm_le_one (hF : F.IsMonomialFrame) (hD : ValueGroupAndRankBounds K F) {L : IntermediateField k Ω} (hL : frameFieldAlgClosure F ≤ L)
    {A : Subalgebra k Ω} (hLA : normLeOneIn L ⊆ A) {z : Ω} (h : IsMonomialTimesUnit F A z) (hz : ‖z‖ ≤ 1) : z ∈ A := by
  have hγ := hD.1 z h.1
  have e : z = F.valuePow (addValReal z) * (F.valuePow (-addValReal z) * z) := by
    rw [← mul_assoc, ← hF.valuePow_add _ hγ _ (neg_mem hγ), add_neg_cancel, xpow_zero hF, one_mul]
  rw [e]
  refine mul_mem (hLA ⟨hL (xpow_mem_frameFieldAlgClosure hF hγ), ?_⟩) h.2
  rw [norm_xpow hF hγ, ← norm_eq_exp_addValReal h.1]
  exact hz

theorem xpow_neg_addValReal_mul_mem_normLeOneIn (hF : F.IsMonomialFrame) (hD : ValueGroupAndRankBounds K F) {M : IntermediateField k Ω}
    (hM : frameFieldAlgClosure F ≤ M) {c : Ω} (hc : c ∈ M) (hc0 : c ≠ 0) : F.valuePow (-addValReal c) * c ∈ normLeOneIn M := by
  have hγ := neg_mem (hD.1 c hc0)
  exact ⟨mul_mem (hM (xpow_mem_frameFieldAlgClosure hF hγ)) hc, (norm_xpow_neg_addValReal_mul_eq_one hF hD hc0).le⟩

end Foliation.Curves.Local.Derivations
