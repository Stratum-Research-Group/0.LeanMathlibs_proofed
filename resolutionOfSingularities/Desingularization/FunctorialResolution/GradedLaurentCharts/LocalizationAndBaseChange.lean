import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (m : Fin r → ℤ) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealCommutesWithMonomialInversion : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r)
    (c : K) (m : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → IsNoetherianRing R → c ≠ 0 → AddMonoidAlgebra.single m c ∈ R →
    (∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m), ∃ (N : ℕ) (y : R), y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ∧
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single m c ^ N = y) ∧
    (∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) → ∃ (N : ℕ) (y : R), y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single m c ^ N = y) ∧
    (∀ y : R, y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R → ∃ h : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m, (⟨_, h⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m))

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra {K' : Type u} [Field K'] [Algebra k K'] (φ : K →+* K') (B : Set K')
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) :=
  Algebra.adjoin k ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
    (fun b => AddMonoidAlgebra.single 0 b) '' B)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealCommutesWithFlatBaseChange : Prop :=
  ∀ (k K K' : Type u) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (r : ℕ)
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K'), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → IsNoetherianRing R →
    ∀ ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R,
      (∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) → ψ.Flat →
    ∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) ↔
      x ∈ Ideal.span ((fun y : R => (⟨AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff),
          Algebra.subset_adjoin (Or.inl ⟨y, y.2, rfl⟩)⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R)) '' {y : R | y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R})

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
