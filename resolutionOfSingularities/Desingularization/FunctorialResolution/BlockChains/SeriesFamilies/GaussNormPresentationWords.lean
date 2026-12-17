import Desingularization.SemistableReduction.SeriesFamilies.GaussNormPresentationWords
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationChains
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V} {R : Subalgebra k K} {l : List (LocalPresentation k K)} (h : c.IsPresentationWordAt R l) :
    ∀ p ∈ l, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p := by
  obtain ⟨l', rfl, h2⟩ := h
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨m, hm, hpm⟩ := exists_left_of_forall₂ h2 p hp
    exact Or.inr ⟨m, hm, hpm⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isPresentationWordAt_of_presentationsAt_eq {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V} {R R' : Subalgebra k K} (hA : ∀ m : PresentationFamily V, m.presentationsAt R = m.presentationsAt R')
    {l : List (LocalPresentation k K)} (h : c.IsPresentationWordAt R l) : c.IsPresentationWordAt R' l := by
  obtain ⟨l', rfl, h2⟩ := h
  exact ⟨l', rfl, h2.imp (fun m p hp => by rw [← hA m]; exact hp)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.preservesCoeffs_composeList_of_isPresentationWordAt (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hI : F.G.IsCoveredByInvariantCharts V)
    {R : Subalgebra k K} (hR : R ∈ V) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) : PreservesCoeffs (composeList l).τ R :=
  preservesCoeffs_composeList hA fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp)).1
end

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
