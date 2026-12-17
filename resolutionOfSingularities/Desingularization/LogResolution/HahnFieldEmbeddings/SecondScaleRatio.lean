import Desingularization.LogResolution.HahnFieldEmbeddings.SurfaceSubstitution
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖ = Y.ru := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ChartDynamics.Specialization.normValuation_gaussVariable Y)
  simpa [normValuation_apply] using h

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := fun h => by
  have h1 := norm_gaussVariable Y
  rw [h, norm_zero] at h1
  exact (ne_of_lt (show (0 : ℝ) < Y.ru by exact_mod_cast Y.ru_pos)) h1

noncomputable def secondScaleRatio (Y : PushedValuationWithFamilies X) : Ω := ((X.ν₂ : K) : Ω) / Y.u

noncomputable def secondScaleRatioNorm (Y : PushedValuationWithFamilies X) : ℝ≥0 := Y.ru⁻¹ * ‖((X.ν₂ : K) : Ω)‖₊

theorem secondScaleRatioNorm_lt_one (Y : PushedValuationWithFamilies X) : secondScaleRatioNorm Y < 1 := by
  have h1 := X.ν_le.1
  have h2 := Y.ru_gt
  have h3 : ‖((X.ν₂ : K) : Ω)‖₊ < Y.ru := by
    by_contra h
    have h' := not_lt.1 h
    have h4 : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := by gcongr
    exact absurd (lt_of_lt_of_le h2 (h4.trans h1)) (lt_irrefl _)
  calc secondScaleRatioNorm Y = Y.ru⁻¹ * ‖((X.ν₂ : K) : Ω)‖₊ := rfl
    _ < Y.ru⁻¹ * Y.ru := mul_lt_mul_of_pos_left h3 (inv_pos.2 Y.ru_pos)
    _ = 1 := inv_mul_cancel₀ Y.ru_pos.ne'

theorem norm_secondScaleRatio (Y : PushedValuationWithFamilies X) : ‖secondScaleRatio Y‖ = secondScaleRatioNorm Y := by
  simp [secondScaleRatio, secondScaleRatioNorm, norm_gaussVariable, div_eq_inv_mul]

theorem norm_secondScaleRatio_le_one (Y : PushedValuationWithFamilies X) : ‖secondScaleRatio Y‖ ≤ 1 := by
  rw [norm_secondScaleRatio]
  exact_mod_cast (secondScaleRatioNorm_lt_one Y).le

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
