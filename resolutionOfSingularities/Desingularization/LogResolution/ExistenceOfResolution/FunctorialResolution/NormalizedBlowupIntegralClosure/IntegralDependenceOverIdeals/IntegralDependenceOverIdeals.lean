import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation.BigradedFiltration
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IntegralDependenceOverIdeals
universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (I : Ideal A) (x : K) : Prop :=
  ∃ (n : ℕ) (a : ℕ → A), (∀ i, a i ∈ I ^ i) ∧
    x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (a (i + 1)) * x ^ (n - i) = 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralClosureReesFiltration (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.BigradedFiltration A K) (𝔠 IS : Ideal A) : Prop :=
  Q.secondIdeal = IS ∧ ∀ ν : ℕ × ℕ, (Q.piece ν : Set K) = {x | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2) x}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IntegralDependenceOverIdeals
