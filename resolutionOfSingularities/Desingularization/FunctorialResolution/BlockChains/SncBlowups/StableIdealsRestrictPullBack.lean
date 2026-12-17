import Desingularization.SemistableReduction.SncBlowups.StableIdealsRestrictPullBack
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StablePreimageIntegralClosure
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.stableIdealsRestrictAndPullBack {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hR : NormalizedClosureProperties k) (hT : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (hB : SubalgebraSpectrumProperties k)
    (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hTor : HasTorusPresentations k) (hK : CoeffPreservationProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableIdealsRestrictAndPullBack k := by
  intro A K' _ _ F' c' ξ ρ φ hres hφ _
  refine ⟨?_, ?_⟩
  · intro σ hσ hφσ
    exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isStable_restrictIdeal_of_le_radical hR hB hV hI hIc hTor hK A F' c' ξ ρ φ hres hφ σ hσ hφσ
  · intro J' hJ'
    exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isStable_preimageIdeal_integralClosureIdeal hR hT hB hV hI hIc hTor hK A F' c' ξ ρ φ hres hφ J' hJ'

end Desingularization.SemistableReduction.SingularLocusIdeals
