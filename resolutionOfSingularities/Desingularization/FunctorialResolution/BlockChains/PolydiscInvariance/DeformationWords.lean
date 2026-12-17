import Desingularization.SemistableReduction.PolydiscInvariance.DeformationWords
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.wordAt_of_sameAt {j} {F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V V' : Desingularization.LogRegularModels.Model k K} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V} {c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' V'}
    (hsame : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c') (htor : c'.tor = c.tor) {R : Subalgebra k K} (hR : R ∈ V') {l : List (LocalPresentation k K)}
    (hl : c'.IsPresentationWordAt R l) : c.IsPresentationWordAt R l := by
  obtain ⟨l', rfl, hl'⟩ := hl
  refine ⟨l', by rw [htor], ?_⟩
  exact forall₂_trans hsame hl' (fun m m' p h1 h2 => by rw [← h1 R hR]; exact h2)

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
