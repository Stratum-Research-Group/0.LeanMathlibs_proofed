import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.RegularParameterQuotients
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TwoOddParameters
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_le_traceIdeal (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal, Ideal.span_le]
  intro f hf
  exact Ideal.subset_span ⟨f, hf, 1, fun g _ => by rw [one_mul]; exact g.2, by rw [mul_one]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_mem_map_oddIdeal_of_two_odd_parameters {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] {d : ℕ} (y : Fin d → R)
    (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) (ho1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (ho2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {x f : R} (hf : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R) {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hh : ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hx : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = f * h) :
    algebraMap R (Localization.AtPrime P) x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) := by
  have hw1 : h * (y j₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hh (y j₁) ho1
  have hw2 : h * (y j₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hh (y j₂) ho2
  have hrel : (⟨_, hw1⟩ : R) * y j₂ = ⟨_, hw2⟩ * y j₁ := Subtype.ext (by
    simp only [MulMemClass.coe_mul]; ring)
  have hprime := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.span_parameter_isPrime (fun j => algebraMap R (Localization.AtPrime P) (y j)) hrsp.1 hrsp.2 j₁
  have hnm := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.parameter_notMem_span_parameter (fun j => algebraMap R (Localization.AtPrime P) (y j)) hrsp.1 hrsp.2 hne
  have hz1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.parameter_ne_zero (fun j => algebraMap R (Localization.AtPrime P) (y j)) hrsp.1 hrsp.2 j₁
  have hw1mem : algebraMap R (Localization.AtPrime P) ⟨_, hw1⟩ ∈
      Ideal.span {algebraMap R (Localization.AtPrime P) (y j₁)} := by
    have : algebraMap R (Localization.AtPrime P) ⟨_, hw1⟩ * algebraMap R (Localization.AtPrime P) (y j₂) ∈
        Ideal.span {algebraMap R (Localization.AtPrime P) (y j₁)} := by
      rw [← map_mul, hrel, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rcases hprime.mem_or_mem this with h' | h'
    · exact h'
    · exact absurd h' hnm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hw1mem
  have hx1 : x * y j₁ = f * ⟨_, hw1⟩ := Subtype.ext (by
    simp only [MulMemClass.coe_mul]; rw [hx]; ring)
  have hxa : algebraMap R (Localization.AtPrime P) x = algebraMap R (Localization.AtPrime P) f * a := by
    apply mul_right_cancel₀ hz1
    rw [← map_mul, hx1, map_mul, ← ha]; ring
  rw [hxa]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hf))

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TwoOddParameters
