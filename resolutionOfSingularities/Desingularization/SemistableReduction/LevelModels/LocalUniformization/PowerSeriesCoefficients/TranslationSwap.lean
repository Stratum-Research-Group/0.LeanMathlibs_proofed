import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SumSwapCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

lemma exists_mapCoeffsSumSwap_eq_of_additive_translation {R₀ R : Subalgebra vk.integer K} (q : K →+* MvPowerSeries σ' K) (hq0 : ∀ f, constantCoeff (q f) = f)
    {T : K} (hT0 : T ≠ 0)
    (hq : ∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) (i : σ')
    {A : MvPowerSeries σ K} (hA : HasCoeffsIn (R₀ : Set K) A)
    (hqx : q (constantCoeff A) = C (constantCoeff A) + C T * X i)
    {uT : MvPowerSeries σ K} (huT1 : constantCoeff uT = 1) {UTi : MvPowerSeries (σ ⊕ σ') K}
    (hUTi : HasCoeffsIn (R : Set K) UTi) (hUT : rename (inlEmbedding σ σ') uT * UTi = 1) :
    ∃ gi : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) gi ∧ killCompl (inrEmbedding σ σ') gi = X i ∧
      killCompl (inlEmbedding σ σ') gi = 0 ∧
      mapCoeffsSumSwap q A = rename (inlEmbedding σ σ') A + rename (inlEmbedding σ σ') (C T * uT) * gi := by
  obtain ⟨H, hHR, hMapEqZero, hHeq⟩ := exists_mapCoeffsSumSwap_eq_rename_add_C_mul q hq0 T hq A hA
  refine ⟨H * UTi, hasCoeffsIn_mul hHR hUTi, ?_, ?_, ?_⟩
  · have h1 := congrArg (killCompl (inrEmbedding σ σ')) hHeq
    rw [killCompl_inrEmbedding_mapCoeffsSumSwap, map_add, killCompl_inrEmbedding_rename_inlEmbedding, map_mul, killCompl_C, hqx, add_right_inj] at h1
    rw [map_mul, killCompl_inrEmbedding_eq_one_of_mul_eq_one huT1 hUT, mul_one]
    exact (eq_of_C_mul_eq_C_mul hT0 h1).symm
  · rw [map_mul, hMapEqZero, zero_mul]
  · rw [hHeq, map_mul, rename_C]
    linear_combination (-(C T * H)) * hUT

lemma exists_mapCoeffsSumSwap_eq_of_multiplicative_translation {R₀ R : Subalgebra vk.integer K} (hR : R₀ ≤ R) (hA' : CoeffSpanProperties vk) (q : K →+* MvPowerSeries σ' K)
    (hq0 : ∀ f, constantCoeff (q f) = f) {T : K} (hT0 : T ≠ 0) (hTR : T ∈ R)
    (hq : ∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) (i : σ') (xi : K)
    (hqx : q xi = C xi * (1 + C T * X i))
    {u : MvPowerSeries σ K} (hu : HasCoeffsIn (R₀ : Set K) u) (hu1 : constantCoeff u = 1)
    {uT : MvPowerSeries σ K} (huT1 : constantCoeff uT = 1) {UTi : MvPowerSeries (σ ⊕ σ') K}
    (hUTi : HasCoeffsIn (R : Set K) UTi) (hUT : rename (inlEmbedding σ σ') uT * UTi = 1) :
    ∃ gi : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) gi ∧ killCompl (inrEmbedding σ σ') gi = X i ∧
      killCompl (inlEmbedding σ σ') gi = 0 ∧
      mapCoeffsSumSwap q (C xi * u) = rename (inlEmbedding σ σ') (C xi * u) * (1 + rename (inlEmbedding σ σ') (C T * uT) * gi) := by
  obtain ⟨H, hHR, hMapEqZero, hHeq⟩ := exists_mapCoeffsSumSwap_eq_rename_add_C_mul q hq0 T hq u hu
  have hUc : HasCoeffsIn (R : Set K) (rename (inlEmbedding σ σ') u) := hasCoeffsIn_rename_inlEmbedding (hasCoeffsIn_mono hR hu)
  obtain ⟨hUiR, hUi⟩ := hA'.coefIn_inv hUc (by rw [constantCoeff_rename, hu1]; exact isUnitIn_one R)
  have hkH : killCompl (inrEmbedding σ σ') H = 0 := by
    have h1 := congrArg (killCompl (inrEmbedding σ σ')) hHeq
    rw [killCompl_inrEmbedding_mapCoeffsSumSwap, map_add, killCompl_inrEmbedding_rename_inlEmbedding, map_mul, killCompl_C] at h1
    simp only [hu1, map_one] at h1
    apply eq_of_C_mul_eq_C_mul hT0
    rw [mul_zero]
    linear_combination -h1
  have hkU := killCompl_inrEmbedding_eq_one_of_mul_eq_one hu1 hUi
  have hkUT := killCompl_inrEmbedding_eq_one_of_mul_eq_one huT1 hUT
  have hXr : rename (inrEmbedding σ σ') (X i : MvPowerSeries σ' K) = (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) :=
    rename_X _ i
  set U := rename (inlEmbedding σ σ') u with hU
  set Xb : MvPowerSeries (σ ⊕ σ') K := X (Sum.inr i) with hXb
  refine ⟨(Xb + H * U⁻¹ + C T * Xb * H * U⁻¹) * UTi,
    hasCoeffsIn_mul (hasCoeffsIn_add (hasCoeffsIn_add (hasCoeffsIn_X _) (hasCoeffsIn_mul hHR hUiR)) (hasCoeffsIn_mul (hasCoeffsIn_mul (hasCoeffsIn_mul (hasCoeffsIn_C hTR) (hasCoeffsIn_X _)) hHR) hUiR)) hUTi, ?_, ?_, ?_⟩
  · simp only [hXb, map_mul, map_add, killCompl_inrEmbedding_X_inr, hkH, hkU, hkUT, killCompl_C]
    simp
  · simp only [hXb, map_mul, map_add, killCompl_inlEmbedding_X_inr, hMapEqZero]
    simp
  · rw [map_mul, mapCoeffsSumSwap_C, hqx, hHeq]
    simp only [map_mul, map_add, map_one, rename_C, hXr]
    linear_combination (-(C xi * C T * U * (Xb + H * U⁻¹ + C T * Xb * H * U⁻¹))) * hUT +
      (-(C xi * C T * (H + C T * Xb * H))) * hUi

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
