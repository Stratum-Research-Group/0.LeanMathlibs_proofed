import Desingularization.SemistableReduction.SeriesFamilies.PresentationWordAppend
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentationComposeCoeffs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.isPresentationWordAt_append (htor : HasTorusPresentations k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {C : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {c c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {mb : PresentationFamily C.X} (hM : c'.M = c.M ++ [mb]) {z : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt z l) {p : LocalPresentation k K} (hp : p ∈ mb.presentationsAt z) : c'.IsPresentationWordAt z (l ++ [p]) := by
  obtain ⟨l', rfl, h⟩ := hl
  refine ⟨l' ++ [p], by rw [htor.congr c'.isTor c.isTor]; rfl, ?_⟩
  rw [hM]
  exact List.rel_append h (List.Forall₂.cons hp List.Forall₂.nil)

end Desingularization.SemistableReduction.BallFamilies.BallCodimension
