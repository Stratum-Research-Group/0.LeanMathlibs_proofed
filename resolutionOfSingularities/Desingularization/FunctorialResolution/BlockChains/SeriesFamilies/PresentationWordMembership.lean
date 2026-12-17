import Desingularization.SemistableReduction.SeriesFamilies.PresentationWordMembership
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimensionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.PairScaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PairScaling.isMember_of_isPresentationWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {z : Subalgebra k K}
    {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) : ∀ p ∈ l, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c z p := by
  obtain ⟨l', rfl, h2⟩ := hl
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨m, hm, hpm⟩ := exists_mem_of_forall₂_of_mem_right h2 p hp
    exact Or.inr ⟨m, hm, hpm⟩

end Desingularization.SemistableReduction.BallFamilies.PairScaling
