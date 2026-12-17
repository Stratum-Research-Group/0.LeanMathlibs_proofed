import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.FormalGaFlowOfNotVisible
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

theorem formalGaFlowExists_of_arcCriterion {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : InertiaActionFixesTaylor k p) (hN : ArcCriterion k p) (hP : InitialCoordsPBasis k p) : FormalGaFlowExists k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hs Y W hV Z _ T hT F U hU
  obtain ⟨tt, htt, -, hdec⟩ := hP K P v η n t s j hj hv hF hs Y
  obtain ⟨hU⟩ := hU
  exact TaylorInLastVariable.nonempty_formalGaFlow_of_not_isVisible hV hT hU tt htt hdec
    (fun g hg => hA K P v η n t s j hj hv hF hs Y W Z T hT g hg)
    (fun N CC h1 h2 h3 => hN K P v η n t s j hj hv hF hs Y W Z T hT N CC h1 h2 h3)

end Desingularization.SemistableReduction.ArtinSchreierDiscs
