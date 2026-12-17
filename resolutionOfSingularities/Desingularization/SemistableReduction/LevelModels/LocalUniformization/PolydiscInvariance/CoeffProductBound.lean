import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScaledPolydiscWeight
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem WeightedLeadingTerm.toFun_coeff_mul_coeff_le_of_isBoundedOnPolydisc_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint vk K} {ρ : σ → ℝ}
    {F G : MvPowerSeries σ K} {s s' t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F s → IsBoundedOnPolydisc w ρ G s' → IsBoundedOnPolydisc w ρ (F * G) t → ∀ d e,
    w.v (coeff d F) * radiusPow ρ d * (w.v (coeff e G) * radiusPow ρ e) ≤ t := by
  intro K _ _ σ _ w ρ F G s s' t hρ hF hG hFG d e
  classical
  obtain ⟨m⟩ := nonempty_monomialOrder (σ := σ)
  have ht : 0 ≤ t := le_trans (mul_nonneg (w.nonneg _) ((isMultiplicativeWeight_radiusPow hρ).2.1 0)) (hFG.2 0)
  apply le_of_forall_mul_pow_le (Finsupp.degree d + Finsupp.degree e)
  intro r hr0 hr1
  have hW : IsMultiplicativeWeight (scaledPolydiscWeight ρ r) := isMultiplicativeWeight_scaledPolydiscWeight hρ hr0
  have key : w.v (coeff d F) * radiusPow ρ d * (w.v (coeff e G) * radiusPow ρ e) * r ^ (Finsupp.degree d + Finsupp.degree e)
      = (w.v (coeff d F) * scaledPolydiscWeight ρ r d) * (w.v (coeff e G) * scaledPolydiscWeight ρ r e) := by
    unfold scaledPolydiscWeight
    rw [pow_add]
    ring
  rw [key]
  have ha0 := mul_nonneg (w.nonneg (coeff d F)) (hW.2.1 d)
  have hb0 := mul_nonneg (w.nonneg (coeff e G)) (hW.2.1 e)
  rcases eq_or_lt_of_le ha0 with ha | ha
  · rw [← ha, zero_mul]
    exact ht
  rcases eq_or_lt_of_le hb0 with hb | hb
  · rw [← hb, mul_zero]
    exact ht
  obtain ⟨A, d₀, hA, hLA⟩ := exists_isWeightedLeadingTerm w hW m F (setOf_le_finite_of_le_mul_pow_degree hr0 hr1 (toFun_coeff_mul_scaledPolydiscWeight_le_mul_pow w hr0 hF)) d ha
  obtain ⟨B, e₀, hB, hLeadingTermRight⟩ := exists_isWeightedLeadingTerm w hW m G (setOf_le_finite_of_le_mul_pow_degree hr0 hr1 (toFun_coeff_mul_scaledPolydiscWeight_le_mul_pow w hr0 hG)) e hb
  have hL := isWeightedLeadingTerm_mul w hW m hF.1 hG.1 hLA hLeadingTermRight hA hB
  have h1 : A * B ≤ t := by
    rw [← hL.2.1]
    exact (toFun_coeff_mul_scaledPolydiscWeight_le_mul_pow w hr0 hFG _).trans (mul_le_of_le_one_right ht (pow_le_one₀ hr0 hr1.le))
  exact (mul_le_mul (hLA.1 d) (hLeadingTermRight.1 e) hb0 hA.le).trans h1

theorem WeightedLeadingTerm.isBoundedOnPolydisc_one_of_monic_eval_eq_zero : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint vk K} {ρ : σ → ℝ}
    {F : MvPowerSeries σ K} {s : ℝ} (P : Polynomial (MvPowerSeries σ K)), (∀ i, 0 ≤ ρ i) → IsBoundedOnPolydisc w ρ F s →
    P.Monic → (∀ i, IsBoundedOnPolydisc w ρ (P.coeff i) 1) → P.eval F = 0 → IsBoundedOnPolydisc w ρ F 1 := by
  intro K _ _ σ _ w ρ F s P hρ hF hP hPc hPF
  classical
  refine ⟨hF.1, fun d => ?_⟩
  obtain ⟨m⟩ := nonempty_monomialOrder (σ := σ)
  apply le_of_forall_mul_pow_le (Finsupp.degree d)
  intro r hr0 hr1
  have hW : IsMultiplicativeWeight (scaledPolydiscWeight ρ r) := isMultiplicativeWeight_scaledPolydiscWeight hρ hr0
  rw [show w.v (coeff d F) * radiusPow ρ d * r ^ Finsupp.degree d = w.v (coeff d F) * scaledPolydiscWeight ρ r d by
    unfold scaledPolydiscWeight
    ring]
  rcases eq_or_lt_of_le (mul_nonneg (w.nonneg (coeff d F)) (hW.2.1 d)) with ha | ha
  · rw [← ha]
    exact zero_le_one
  obtain ⟨A, d₀, hA, hLA⟩ := exists_isWeightedLeadingTerm w hW m F (setOf_le_finite_of_le_mul_pow_degree hr0 hr1 (toFun_coeff_mul_scaledPolydiscWeight_le_mul_pow w hr0 hF)) d ha
  refine le_trans (hLA.1 d) ?_
  by_contra hA1
  push Not at hA1
  have heq : F ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree, P.coeff i * F ^ i) := by
    have h := hPF
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at h
    linear_combination h
  have hL := isWeightedLeadingTerm_pow w hW m hF.1 hLA hA P.natDegree
  have hv := hL.2.1
  have hmem : coeff (P.natDegree • d₀) (∑ i ∈ Finset.range P.natDegree, P.coeff i * F ^ i) ∈ w.R := by
    rw [map_sum]
    exact sum_mem fun i _ => hasCoeffsIn_mul w (hPc i).1 (hasCoeffsIn_pow w hF.1 i) _
  rw [heq, map_neg, toFun_neg w hmem, map_sum] at hv
  have hlt : w.v (∑ i ∈ Finset.range P.natDegree, coeff (P.natDegree • d₀) (P.coeff i * F ^ i))
      * scaledPolydiscWeight ρ r (P.natDegree • d₀) < A ^ P.natDegree := by
    refine toFun_sum_mul_lt w _ _ (fun i _ => hasCoeffsIn_mul w (hPc i).1 (hasCoeffsIn_pow w hF.1 i) _) (hW.2.1 _)
      (pow_pos hA _) (fun i hi => ?_)
    have hb := toFun_coeff_mul_weight_le w hW (hPc i).1 (hasCoeffsIn_pow w hF.1 i) zero_le_one (pow_pos hA i).le
      (toFun_coeff_mul_scaledPolydiscWeight_le w hρ hr0 hr1.le (hPc i)) (isWeightedLeadingTerm_pow w hW m hF.1 hLA hA i).1 (P.natDegree • d₀)
    rw [one_mul] at hb
    exact hb.trans_lt (pow_lt_pow_right₀ hA1 (Finset.mem_range.mp hi))
  linarith

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
