import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformationCount
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckNormalizer
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Freeness
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformationExistence
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FirstBreak
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem exists_deckTransformation : ExistsDeckTransformation k p :=
  exists_deckTransformation_of_isIso (hom_point k p) (finiteZeros (k := k) (p := p)) firstBreak_of_prime (hom_block k p) HullDynamics.exists_taylorExpansion
    HullDynamics.ClosedFiniteLocus.universal_extension GeometricFields.exists_root_of_nested (expansion_exists _) (continuous_of_isClosed k p)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction
