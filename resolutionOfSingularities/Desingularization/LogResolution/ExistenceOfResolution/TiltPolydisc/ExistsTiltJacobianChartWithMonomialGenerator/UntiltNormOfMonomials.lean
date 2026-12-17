import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPointAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.UntiltNormOfMonomials
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_eq_iSup {ι : Type*} (T : Finset ι) (hT : T.Nonempty) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∃ i ∈ T, g i = ⨆ i ∈ T, g i := by
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image g hT
  exact ⟨i, hi, le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T g hi) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg T g (hg i) hmax)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_prod (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ι : Type*} (s : Finset ι)
    (f : ι → WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f i) := by
  classical
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact hN.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hN.2.1, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_pow (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ^ k := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hd
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact hN.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | succ k ih => rw [pow_succ, hN.2.1, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_monomial_pos (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (δ : Fin n → ℕ) (hδ : ∀ l, l ∉ C.xs → δ l = 0) :
    0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ δ l)) := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_prod V hd]
  refine Finset.prod_pos fun l _ => ?_
  rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_pow V hd]
  by_cases hl' : l ∈ C.xs
  · refine pow_pos ?_ _
    obtain ⟨w, hw, he⟩ := hl.1 l hl'
    rw [he, hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
    have hne : τ₀ l ≠ 0 := by
      intro h0
      apply hl.2.1
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h0]; exact zero_pow (by have := C.α_pos l hl'; omega))
    exact pos_iff_ne_zero.2 fun h => hne (V.eq_zero _ h)
  · rw [hδ l hl', pow_zero]; exact one_pos

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltNorm_unit_ratio (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {n : ℕ} {S₁ : Type u} [CommRing S₁]
    (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S₁) (z₁ : Ideal S₁) [hz : z₁.IsPrime] (hq0 : (Ideal.span {C₁.equation p}).IsPrime)
    (hFz : C₁.equation p ∈ z₁) (hpz : (p : S₁) ∈ z₁) (hp0 : (p : S₁) ∉ Ideal.span {C₁.equation p})
    (hxα : (∏ l, C₁.coord l ^ C₁.α l) ∈ z₁) (ht : ∀ i ∈ C₁.xs, C₁.coord i ∉ Ideal.span {C₁.equation p})
    {ι : Type*} (T : Finset ι) (a m c : ι → S₁) (X : S₁)
    (hm : ∀ i ∈ T, m i ∉ z₁) (hrel : ∀ i ∈ T, m i * a i - X * c i ∈ Ideal.span {C₁.equation p})
    (hX : ∀ (j' : S₁ →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁ j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C₁.equation p)) →
      0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' X))
    (hsup : ∀ (j' : S₁ →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁ j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C₁.equation p)) →
      ∃ i ∈ T, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' (a i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' X)) :
    ∃ i ∈ T, c i ∉ z₁ := by
  have hle : Ideal.span {C₁.equation p} ≤ z₁ := by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hFz
  obtain ⟨j', τ', hl, hd, -, hz'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_untilt_point_at_prime V hF1 hAC n S₁ C₁ z₁ (Ideal.span {C₁.equation p}) hz hq0 hle
    (Ideal.mem_span_singleton_self _) hpz hp0 hxα ht
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  by_contra hall
  push_neg at hall
  obtain ⟨i, hi, heq⟩ := hsup j' τ' hl hd
  have hm1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' (m i)) = 1 :=
    le_antisymm (hN.2.2.2.2.2.1 _) (not_lt.1 fun h => hm i hi ((hz' _).1 h))
  have hc1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' (c i)) < 1 := (hz' _).2 (hall i hi)
  have hr : j' (m i * a i) - j' (X * c i) ∈ Ideal.span {j' (C₁.equation p)} := by
    obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton.1 (hrel i hi)
    rw [← map_sub, hd', map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h2 := hN.2.2.2.2.2.2.1 _ _ hr
  rw [map_mul, map_mul, hN.2.1, hN.2.1, hm1, one_mul, heq] at h2
  have hXp := hX j' τ' hl hd
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' X) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' (c i)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' X) :=
    mul_lt_of_lt_one_right hXp hc1
  rw [← h2] at this
  exact lt_irrefl _ this

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.UntiltNormOfMonomials
