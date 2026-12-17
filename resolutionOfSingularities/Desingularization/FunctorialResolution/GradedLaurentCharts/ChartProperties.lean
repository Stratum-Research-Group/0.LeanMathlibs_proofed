import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
universe u

section

open AddMonoidAlgebra

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocallyEqualsOddIdeal : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → IsNoetherianRing R → ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      ∀ (d : ℕ) (y : Fin d → R), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ≤ P →
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P))

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartHasParityFactorization : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r),
    D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG →
    ∀ (c : K) (n : Fin r → ℤ), c ≠ 0 → ∀ h : AddMonoidAlgebra.single n c ∈ R,
      (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (cπ * c) (nπ + n) Dset

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartDivisorIdealAvoidsDivisors : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r),
    D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG →
    ∀ (c : K) (n : Fin r → ℤ), c ≠ 0 → ∀ h : AddMonoidAlgebra.single n c ∈ R,
      (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R →
      ∀ D' ∈ Dset, ∀ D₀ ∉ Dset, ∀ P ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (cπ * c) (nπ + n)).minimalPrimes,
        ¬ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) c n (dG D₀)) ≤ P

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChartOddIdealLocallyPrincipal : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (s : ℕ)
    (zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (Dset : Finset (Fin r))
    (dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r),
    D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG →
    ∀ (c : K) (n : Fin r → ℤ), c ≠ 0 → ∀ h : AddMonoidAlgebra.single n c ∈ R,
      (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R →
      ∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) P →
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ≤ P →
        ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n),
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)).map (algebraMap _ (Localization.AtPrime P)) =
            Ideal.span {algebraMap _ (Localization.AtPrime P) z}

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
