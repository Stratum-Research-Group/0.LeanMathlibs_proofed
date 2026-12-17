import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalizationAtCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem setupProperties_of_normBoundOfNonunitsAtLocalization (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hML : NormBoundOfNonunitsAtLocalization vk) : SetupProperties vk := by
  intro K _ _ j K₀ χ η A R₀ P hS
  obtain ⟨p, hp, rfl⟩ := hS.mem
  have hA : A ≤ localizationAt A p := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.le_localizationAt A p
  refine ⟨CenterLocalization.essFiniteType_of_fg_of_isFractionSubalgebra hS.fg hS.frac, CenterLocalization.isLocalSubalgebra_localizationAt hp,
    CenterLocalization.nonunitsBoundedAwayFromOne_localizationAt hML hp hS.val hS.fg hS.cen, hA, ?_, ?_⟩
  · intro f hf
    exact (hS.cen.2 f (hA hf)).1
  · intro R hR hAR
    exact CenterLocalization.localizationAt_le_of_hasCenter hp hS.cen hR hAR

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
