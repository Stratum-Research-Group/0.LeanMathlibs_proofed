import Desingularization.SemistableReduction.SeriesFamilies.TranscendenceDegreeRank
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocalDominatingModels
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TranscendenceDegree
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TranscendenceDegree.exists_isPresentationWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {R : Subalgebra k K}
    (hR : R ∈ V) : ∃ l, c.IsPresentationWordAt R l := by
  obtain ⟨l', hl'⟩ := exists_forall₂_of_forall_exists (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M (by
    intro m _
    obtain ⟨i, hi⟩ := m.cover R hR
    exact ⟨m.p i, i, rfl, R, hi, dominates_refl R⟩)
  exact ⟨c.tor :: l', l', rfl, hl'⟩

end Desingularization.SemistableReduction.BallFamilies.TranscendenceDegree
