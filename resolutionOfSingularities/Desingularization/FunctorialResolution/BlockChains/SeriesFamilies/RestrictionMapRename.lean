import Desingularization.SemistableReduction.SeriesFamilies.RestrictionMapRename
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.IdealSheafMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.preservesCoeffs_composeList_of_isPresentationWordAt (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {R : Subalgebra k K} (hR : R ∈ F.X)
    {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) : PreservesCoeffs (composeList l).τ (R : Set K) :=
  hSA.word_keeps l R.zero_mem fun p hp => (hC.mapsCoeffsInto_of_isMember c F.var F.inv hR ((hC.word_ok c hR hl).1 p hp)).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.mapsToUnitMultiple_composeList_of_mem_monomials (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) (hM : NormalizedBlowupModelProperties k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {R : Subalgebra k K}
    (hR : R ∈ F.X) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) :
    MapsToUnitMultiple R (composeList l).τ m :=
  hSA.word_scales l (fun p hp => (hC.mapsCoeffsInto_of_isMember c F.var F.inv hR ((hC.word_ok c hR hl).1 p hp)).1)
    fun p hp => ((hC.pi c (hM.self F).1 (isOpenIn_self F) F.inv).2 R hR p ((hC.word_ok c hR hl).1 p hp)).2 m hm

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) [IsLocalRing z] {σ : Type}

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ σ' : Type} (e : σ ↪ σ')

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
