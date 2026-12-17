import Desingularization.SemistableReduction.EquivariantFamilies.SurfaceSubstitution
import Desingularization.SemistableReduction.StableCharts.GaussTupleVariables
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.PushedEmbedding Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem norm_parameter (Y : PushedValuation X) : ‖Y.u‖ = Y.ru := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (TowerExtensions.Specialization.normValuation_parameter Y)
  simpa [normValuation_apply] using this

theorem parameter_ne_zero (Y : PushedValuation X) : Y.u ≠ 0 := fun h => by
  have := norm_parameter Y
  rw [h, norm_zero] at this
  exact (ne_of_lt (show (0 : ℝ) < Y.ru by exact_mod_cast Y.ru_pos)) this

noncomputable def secondNormalizerRatio (Y : PushedValuation X) : Ω := ((X.ν₂ : K) : Ω) / Y.u

noncomputable def secondNormalizerRatioNorm (Y : PushedValuation X) : ℝ≥0 := Y.ru⁻¹ * ‖((X.ν₂ : K) : Ω)‖₊

theorem secondNormalizerRatioNorm_lt_one (Y : PushedValuation X) : secondNormalizerRatioNorm Y < 1 := by
  have h1 := X.ν_le.1
  have h2 := Y.ru_gt
  have h3 : ‖((X.ν₂ : K) : Ω)‖₊ < Y.ru := by
    by_contra h
    have h' : Y.ru ≤ ‖((X.ν₂ : K) : Ω)‖₊ := not_lt.1 h
    have : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := by gcongr
    exact absurd (lt_of_lt_of_le h2 (this.trans h1)) (lt_irrefl _)
  calc secondNormalizerRatioNorm Y = Y.ru⁻¹ * ‖((X.ν₂ : K) : Ω)‖₊ := rfl
    _ < Y.ru⁻¹ * Y.ru := mul_lt_mul_of_pos_left h3 (inv_pos.2 Y.ru_pos)
    _ = 1 := inv_mul_cancel₀ Y.ru_pos.ne'

theorem norm_secondNormalizerRatio (Y : PushedValuation X) : ‖secondNormalizerRatio Y‖ = secondNormalizerRatioNorm Y := by
  simp [secondNormalizerRatio, secondNormalizerRatioNorm, norm_parameter, div_eq_inv_mul]

theorem norm_secondNormalizerRatio_le_one (Y : PushedValuation X) : ‖secondNormalizerRatio Y‖ ≤ 1 := by
  rw [norm_secondNormalizerRatio]; exact_mod_cast (secondNormalizerRatioNorm_lt_one Y).le

end Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion
