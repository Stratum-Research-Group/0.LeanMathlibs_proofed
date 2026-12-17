import Desingularization.LogResolution.PresentationChains.PresentationFamilies
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.Functorial.TorusFamilyChains
open Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def AbsorbsPresentation (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) (p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) : Prop :=
  (∃ φ : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ → MvPowerSeries ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ ⊕ Fin p.N) K,
      (∀ i, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (φ i) ∧ constantCoeff (φ i) = 0) ∧
      ∀ f, _root_.Desingularization.SemistableReduction.BallPresentations.compExpand (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ p.τ f = subst φ ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f)) ∧
  (∃ φ' : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ → MvPowerSeries (Fin p.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ) K,
      (∀ i, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (φ' i) ∧ constantCoeff (φ' i) = 0) ∧
      ∀ f, _root_.Desingularization.SemistableReduction.BallPresentations.compExpand p.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f = subst φ' ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f))

structure TorusFamilyChain {j} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) (V : _root_.Desingularization.LogRegularModels.Model k K) where
  torusPres : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K
  isTor : _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation F.G torusPres
  families : List (_root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V)
  πst : ∀ m ∈ families, m.IsStable V (_root_.Desingularization.LogRegularModels.pullback F.X F.π)
  rad : ∀ m ∈ families, ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (m.A i), (m.p i).T ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R
  commT : ∀ m ∈ families, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R torusPres q
  blockLength : ℕ := 0
  comm : (families.drop blockLength).Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R p q
  commute_across_block : ∀ m ∈ families.take blockLength, ∀ m' ∈ families.drop blockLength, ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R p q := by
    intro m hm; simp at hm
  absorbs : 0 < blockLength → ∀ R ∈ V, ∀ l', List.Forall₂ (fun (m : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V) p => p ∈ m.presentationsAt R) (families.take blockLength) l' →
    ∀ p ∈ torusPres :: l', Desingularization.Functorial.TorusFamilyChains.AbsorbsPresentation (torusPres :: l') p := by
    intro h; exact absurd h (Nat.lt_irrefl 0)
  unit : ∀ m ∈ families, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, _root_.Desingularization.LogRegularModels.IsUnitIn R q.T →
    _root_.Desingularization.SemistableReduction.BallPresentations.IsLogSubmersive (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList [torusPres, q])

end Desingularization.Functorial.TorusFamilyChains
