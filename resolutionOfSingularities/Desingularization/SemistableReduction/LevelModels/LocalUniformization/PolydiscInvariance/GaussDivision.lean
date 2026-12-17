import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeminormPointLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RankOneValuation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GaussLemmaPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_of_mul_eq_of_hasUnitCoeff (hK : KrullDomainProperty vk) {R : Subalgebra vk.integer K} (hR : IsPoint R) {σ : Type} [Finite σ]
    {H F G : MvPowerSeries σ K} {y : K} (hH : HasCoeffsIn (R : Set K) H) (hU : HasUnitCoeff R H) (hy : y ≠ 0)
    (hF : HasCoeffsIn (R : Set K) (C y * F)) (hG : HasCoeffsIn (R : Set K) G) (hE : H * F = G) : HasCoeffsIn (R : Set K) F := by
  intro e
  refine (hK.mem hR).mpr fun ξ hξ h1 => ?_
  have hRξ : R ≤ ξ := by
    obtain ⟨p, -, rfl⟩ := hξ
    exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.le_localizationAt R p
  obtain ⟨w, hw⟩ := Desingularization.SemistableReduction.LevelSubrings.RankOneValuation.exists_real_valuation_mem_iff_le_one ξ h1.1 h1.2.1 h1.2.2
  obtain ⟨d, hd⟩ := hU
  have hwd : w (coeff d H) = 1 := by
    refine le_antisymm ((hw _).mp (hRξ hd.1)) ?_
    have h2 := (hw _).mp (hRξ hd.2.2)
    rw [map_inv₀] at h2
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hd.2.1))).1 h2
  have hy0 : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  have hb : ∀ e, w (coeff e F) ≤ (w y)⁻¹ := fun e => by
    have h3 : w y * w (coeff e F) ≤ 1 := by
      have h4 := (hw _).mp (hRξ (hF e))
      rwa [coeff_C_mul, map_mul] at h4
    calc w (coeff e F) = (w y)⁻¹ * (w y * w (coeff e F)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hy0, one_mul]
      _ ≤ (w y)⁻¹ * 1 := mul_le_mul' le_rfl h3
      _ = (w y)⁻¹ := mul_one _
  have h := Desingularization.SemistableReduction.LevelSubrings.mvPowerSeries_gauss_lemma w H F 1 (w y)⁻¹ 1 (fun d => (hw _).mp (hRξ (hH d))) hb
    (fun n => by rw [hE]; exact (hw _).mp (hRξ (hG n))) d e
  rw [hwd, one_mul] at h
  exact (hw _).mpr h

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
