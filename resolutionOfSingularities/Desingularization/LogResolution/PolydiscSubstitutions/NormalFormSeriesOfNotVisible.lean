import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.FormalFlowOfNotVisible
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

theorem existsNormalFormSeriesOfNotVisible_of_arcCriterion {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : ExistsActionFixingTaylorBase k p) (hN : ArcCriterion k p) (hP : ExistsNormalFormPBasis k p) : ExistsNormalFormSeriesOfNotVisible k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W hV Z _ T hT F U hU
  obtain ⟨tt, htt, -, hdec⟩ := hP K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1
  obtain ⟨hU⟩ := hU
  exact IterativeFlow.nonempty_formalFlowData_of_not_isVisible hV hT hU tt htt hdec
    (fun g hg => hA K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W Z T hT g hg)
    (fun N CC h1 h2 h3 => hN K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W Z T hT N CC h1 h2 h3)

end Desingularization.LogResolution.ArtinSchreierFlows
