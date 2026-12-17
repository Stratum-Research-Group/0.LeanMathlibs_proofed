import Desingularization.SemistableReduction.SncBlowups.ModelPresentations
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ModelDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelDomination.isMember_iff_of_samePresentations {j : ℕ} {F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V V' : Desingularization.LogRegularModels.Model k K} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V} {c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' V'}
    (ht : c'.tor = c.tor) (hs : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c') {R : Subalgebra k K} (hR : R ∈ V') {p : LocalPresentation k K} :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c' R p ↔ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p := by
  constructor
  · rintro (rfl | ⟨m', hm', hp⟩)
    · exact Or.inl ht
    · obtain ⟨m, hm, h⟩ := forall₂_exists_of_mem_right hs m' hm'
      exact Or.inr ⟨m, hm, (h R hR) ▸ hp⟩
  · rintro (rfl | ⟨m, hm, hp⟩)
    · exact Or.inl ht.symm
    · obtain ⟨m', hm', h⟩ := forall₂_exists_of_mem_left hs m hm
      exact Or.inr ⟨m', hm', (h R hR).symm ▸ hp⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ModelDomination
