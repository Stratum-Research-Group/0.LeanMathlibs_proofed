import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SeriesEmbedding
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem existsExponent_of_nonnegativeSeries {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : seriesAction k p) (hN : NonnegativeSeries k p) (hP : transformedBasis k p) : ExistsExponent k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y W hV Z _ T hT F U hU
  obtain ⟨tt, htt, -, hdec⟩ := hP K P v η n t s j hj hv hF hs Y
  obtain ⟨hU⟩ := hU
  exact IteratedComparisonMap.exists_baseSet hV hT hU tt htt hdec
    (fun g hg => hA K P v η n t s j hj hv hF hs Y W Z T hT g hg)
    (fun N CC h1 h2 h3 => hN K P v η n t s j hj hv hF hs Y W Z T hT N CC h1 h2 h3)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
