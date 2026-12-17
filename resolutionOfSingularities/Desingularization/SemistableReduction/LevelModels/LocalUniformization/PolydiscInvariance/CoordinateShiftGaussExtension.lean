import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfImageTransport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem coordinateShiftExtendsToGaussExtension : CoordinateShiftExtendsToGaussExtension vk := by
  intro K K' _ _ _ _ Ω _ _ _ _ s i v P P' L L' h u α α' Ax hP hP' _ hPi hPv hAx hE
  refine ⟨CoordinateShiftTransport.transportCoordinateShift P' L' hP' α', ⟨fun f a => ?_, fun b f hf => ?_⟩,
    fun f z hz n => CoordinateShiftTransport.coeff_transportCoordinateShift P' L' hP' α' f z hz n⟩
  · obtain ⟨g, hg⟩ := (hP f).1 f.2
    have hz : ((IntermediateField.inclusion h f : L') : Ω) = P' (i g) := by
      rw [hPi]
      exact hg.symm
    rw [CoordinateShiftTransport.coeff_transportCoordinateShift P' L' hP' α' (i g) _ hz a, hE.1, hPi]
    exact (hAx g f hg.symm a).symm
  · exact CoordinateShiftTransport.transportCoordinateShift_eq_C P' L' hP' α' (v b) f (by rw [hf, hPv]) (hE.2 b)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
