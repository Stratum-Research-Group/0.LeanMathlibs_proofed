import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] (r : ℕ) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  ⨅ D : Fin r, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := R ⊓ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  (integralClosure S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm (τ : Fin r → K) (c : K) (wt : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r :=
  AddMonoidAlgebra.single 0 (c ^ 2 * ∏ D : Fin r, τ D ^ (-(wt D)))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotientFormula : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (τ : Fin r → K),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → (∀ D, τ D ≠ 0) →
    (∀ D, AddMonoidAlgebra.single (2 • Pi.single D (1 : ℤ)) (τ D) ∈ R ∧
      AddMonoidAlgebra.single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ ∈ R) →
    ∀ (m : ℕ) (c : Fin (m + 1) → K) (wt : Fin (m + 1) → Fin r → ℤ), (∀ i, c i ≠ 0) →
      (∀ i, AddMonoidAlgebra.single (wt i) (c i) ∈ R) →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
          Set.range (fun i => AddMonoidAlgebra.single (wt i) (c i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (wt 0))))) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
          Set.range (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c i) (wt i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((c 0) ^ 2 * ∏ D : Fin r, τ D ^ (-(wt 0 D))) 0))))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotientFormulaGeneral : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (τ : Fin r → K),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → (∀ D, τ D ≠ 0) →
    (∀ D, (AddMonoidAlgebra.single (2 • Pi.single D (1 : ℤ)) (τ D) ∈ R ∧
        AddMonoidAlgebra.single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ ∈ R) ∨
      ∀ f ∈ R, ∀ n ∈ (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, n D = 0) →
    ∀ (m : ℕ) (c : Fin (m + 1) → K) (wt : Fin (m + 1) → Fin r → ℤ), (∀ i, c i ≠ 0) →
      (∀ i, AddMonoidAlgebra.single (wt i) (c i) ∈ R) →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
          Set.range (fun i => AddMonoidAlgebra.single (wt i) (c i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (wt 0))))) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
          Set.range (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c i) (wt i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((c 0) ^ 2 * ∏ D : Fin r, τ D ^ (-(wt 0 D))) 0))))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
