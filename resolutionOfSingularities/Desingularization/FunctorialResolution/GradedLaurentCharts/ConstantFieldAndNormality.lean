import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop :=
  ∀ x : K, ∃ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R, ∃ b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R, b ≠ 0 ∧ AddMonoidAlgebra.single 0 x * b = a

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariantImpliesNormal : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent R = R

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroOfTraceChartFormula : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r),
    D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField R →
    ∀ (m : ℕ) (c : Fin (m + 1) → K) (n : Fin (m + 1) → Fin r → ℤ), (∀ i, c i ≠ 0) →
      (∀ i, ∃ h : AddMonoidAlgebra.single (n i) (c i) ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) →
      (∀ x : R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R →
        ∃ a : Fin (m + 1) → R, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single (n i) (c i)) →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R (c 0) (n 0))) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
          Set.range (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c i) (n i) *
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((c 0) ^ 2 * ∏ D' : Fin r, τ D' ^ (-(n 0 D'))) 0))))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
