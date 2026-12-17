import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SurfaceSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleVariables
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_radiusVar (Y : PushedValuationData X) : ‖Y.u‖ = Y.ru := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (BallDynamics.Specialization.normValuation_distinguishedVar Y)
  simpa [normValuation_apply] using this

theorem radiusVar_ne_zero (Y : PushedValuationData X) : Y.u ≠ 0 := fun h => by
  have := norm_radiusVar Y
  rw [h, norm_zero] at this
  exact (ne_of_lt (show (0 : ℝ) < Y.ru by exact_mod_cast Y.ru_pos)) this

noncomputable def secondScaleRatio (Y : PushedValuationData X) : Ω := ((X.ν₂ : K) : Ω) / Y.u

noncomputable def secondScaleRadiusRatio (Y : PushedValuationData X) : ℝ≥0 := Y.ru⁻¹ * ‖((X.ν₂ : K) : Ω)‖₊

theorem secondScaleRadiusRatio_lt_one (Y : PushedValuationData X) : secondScaleRadiusRatio Y < 1 := by
  have h1 := X.ν_le.1
  have h2 := Y.ru_gt
  have h3 : ‖((X.ν₂ : K) : Ω)‖₊ < Y.ru := by
    by_contra h
    have h' : Y.ru ≤ ‖((X.ν₂ : K) : Ω)‖₊ := not_lt.1 h
    have : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := by gcongr
    exact absurd (lt_of_lt_of_le h2 (this.trans h1)) (lt_irrefl _)
  calc secondScaleRadiusRatio Y = Y.ru⁻¹ * ‖((X.ν₂ : K) : Ω)‖₊ := rfl
    _ < Y.ru⁻¹ * Y.ru := mul_lt_mul_of_pos_left h3 (inv_pos.2 Y.ru_pos)
    _ = 1 := inv_mul_cancel₀ Y.ru_pos.ne'

theorem norm_secondScaleRatio (Y : PushedValuationData X) : ‖secondScaleRatio Y‖ = secondScaleRadiusRatio Y := by
  simp [secondScaleRatio, secondScaleRadiusRatio, norm_radiusVar, div_eq_inv_mul]

theorem norm_secondScaleRatio_le_one (Y : PushedValuationData X) : ‖secondScaleRatio Y‖ ≤ 1 := by
  rw [norm_secondScaleRatio]
  exact_mod_cast (secondScaleRadiusRatio_lt_one Y).le

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
