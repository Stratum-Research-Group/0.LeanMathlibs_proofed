import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StablePreimageIntegralClosure
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

theorem stableIdealsRestrictAndPullBack {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hR : NormalizedClosureProperties k) (hT : StrictlyStableProperties k) (hB : SubalgebraSpectrumProperties k)
    (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hTor : HasTorusPresentations k) (hK : CoeffPreservationProperties k) : StableIdealsRestrictAndPullBack k := by
  intro A K' _ _ F' c' ξ ρ φ hres hφ _
  refine ⟨?_, ?_⟩
  · intro σ hσ hφσ
    exact StableIdealsRestrictAndPullBack.isStable_restrictIdeal_of_le_radical hR hB hV hI hIc hTor hK A F' c' ξ ρ φ hres hφ σ hσ hφσ
  · intro J' hJ'
    exact StableIdealsRestrictAndPullBack.isStable_preimageIdeal_integralClosureIdeal hR hT hB hV hI hIc hTor hK A F' c' ξ ρ φ hres hφ J' hJ'

end Desingularization.SemistableReduction.SingularLocusIdeals
