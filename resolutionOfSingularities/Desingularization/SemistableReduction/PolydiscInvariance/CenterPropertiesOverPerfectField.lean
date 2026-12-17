import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CenterLocalization
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

theorem setupCenterProperties_of_perfectBaseField (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : MinimalCenteredSubalgebraOfTorusInvariantData k := by
  intro K _ _ j K₀ χ η A R₀ P hS
  obtain ⟨p, hp, rfl⟩ := hS.mem
  have hA : A ≤ Desingularization.LogRegularModels.localizationAt A p := Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt A p
  refine ⟨LocalizationAtCenter.essFiniteType_of_fg_of_spansFractionField hS.fg hS.frac, LocalizationAtCenter.isLocalSubalgebra_localizationAt hp,
    LocalizationAtCenter.maximalIdealNormBounded_localizationAt hp hS.val hS.fg hS.cen, hA, ?_, ?_⟩
  · intro f hf
    exact (hS.cen.2 f (hA hf)).1
  · intro R hR hAR
    exact LocalizationAtCenter.localizationAt_le_of_hasCenter hp hS.cen hR hAR

end Desingularization.SemistableReduction.CubeTranslations
