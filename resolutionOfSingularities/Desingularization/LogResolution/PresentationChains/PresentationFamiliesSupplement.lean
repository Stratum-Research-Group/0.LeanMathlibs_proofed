import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.Statements

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) (p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) : Prop :=
  (∃ φ : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ → MvPowerSeries ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ ⊕ Fin p.N) K,
      (∀ i, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (φ i) ∧ constantCoeff (φ i) = 0) ∧
      ∀ f, _root_.Desingularization.SemistableReduction.BallPresentations.compExpand (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ p.τ f = subst φ ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f)) ∧
  (∃ φ' : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ → MvPowerSeries (Fin p.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ) K,
      (∀ i, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (φ' i) ∧ constantCoeff (φ' i) = 0) ∧
      ∀ f, _root_.Desingularization.SemistableReduction.BallPresentations.compExpand p.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f = subst φ' ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f))

def _root_.Desingularization.SemistableReduction.BallPresentations.IsAdmissibleWord (R : Subalgebra k K) (b : ℕ) (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) : Prop :=
  (l.drop (b + 1)).Pairwise (_root_.Desingularization.SemistableReduction.BallPresentations.Commutes R) ∧ (∀ p ∈ l.take (b + 1), ∀ q ∈ l.drop (b + 1), _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R p q) ∧
    (0 < b → ∀ p ∈ l.take (b + 1), _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (l.take (b + 1)) p)

end Desingularization.SemistableReduction.BallPresentations

