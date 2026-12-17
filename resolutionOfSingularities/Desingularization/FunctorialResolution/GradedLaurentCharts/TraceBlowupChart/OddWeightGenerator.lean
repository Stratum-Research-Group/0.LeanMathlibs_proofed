import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.EvenWeightElements
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.GeneratorPowerMultiples
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.OddWeightGenerator
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}
variable {s0 : ℕ} {zG : Fin s0 → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} {τ : Fin r → K}
    {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.odd_weight_of_generator_mem_prime (hL : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocallyEqualsOddIdeal.{u}) (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) (hc : c ≠ 0)
    (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgt : (⟨_, hs⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n))
    [hP : P.IsPrime] (hPh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) P)
    (hgP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∈ P) : Odd (n D) := by
  by_contra hn
  obtain ⟨s', q, hq, hqe, hs'P, hs'g⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_even_weight_notMem_mul_mem_oddIdeal hL hI hc hs P hPh hgP hgt (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single n c)
  have hm := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_isMultipleOfGeneratorPow_of_mem_oddIdeal (D := D) hc hs hI.1 hs'g).1 (q + n)
    (by rw [Pi.add_apply]; exact hqe.add (Int.not_odd_iff_even.1 hn))
  have hhom : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((s' * ⟨_, hs⟩ : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (q + n) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul hq (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single n c)
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ _ hhom] at hm
  obtain ⟨y, hy, he⟩ := hm
  have e2 : (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single n c * y := by
    apply mul_right_cancel₀ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_ne_zero hc (m := n))
    have e1 : ((s' * ⟨_, hs⟩ : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single n c := rfl
    rw [e1] at he
    rw [he]
    ring
  apply hs'P
  have e3 : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart s'.2⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) = ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ * ⟨y, hy⟩ :=
    Subtype.ext e2
  rw [e3]
  exact P.mul_mem_right _ hgP

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_notMem_isMultipleOfGeneratorPow_two_of_mem_traceIdeal (hL : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocallyEqualsOddIdeal.{u}) (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) (hc : c ≠ 0)
    (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n))
    [hP : P.IsPrime] (hPh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) P)
    (hgP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∈ P) :
    ∀ t : R, t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R → ∀ w, Even (w D) →
      ∃ s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n, s ∉ P ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 2 ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) w) := by
  intro t ht w hw
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hI.1
  have ht' : (⟨_, hR t t.2 w⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_traceIdeal (D := D) hR t ht w _
  obtain ⟨s', q, hq, hqe, hs'P, hs't⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_even_weight_notMem_mul_mem_oddIdeal hL hI hc hs P hPh hgP ht' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ w)
  refine ⟨_, hs'P, ?_⟩
  have hm := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_isMultipleOfGeneratorPow_of_mem_oddIdeal (D := D) hc hs hR hs't).1 (q + w)
    (by rw [Pi.add_apply]; exact hqe.add hw)
  have hhom : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((s' * ⟨_, hR t t.2 w⟩ : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (q + w) :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul hq (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ w)
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ _ hhom] at hm
  exact hm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.algebraMap_generator_mem_map_oddIdeal (hL : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocallyEqualsOddIdeal.{u}) (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) (hc : c ≠ 0)
    (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgt : (⟨_, hs⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n))
    [hP : P.IsPrime] (hPh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) P)
    (hgP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∈ P) :
    algebraMap _ (Localization.AtPrime P) (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∈
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)).map (algebraMap _ (Localization.AtPrime P)) := by
  obtain ⟨s', q, -, -, hs'P, hs'g⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_even_weight_notMem_mul_mem_oddIdeal hL hI hc hs P hPh hgP hgt (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single n c)
  have hu : IsUnit (algebraMap _ (Localization.AtPrime P)
      (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart s'.2⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)) :=
    IsLocalization.map_units (M := P.primeCompl) _ ⟨_, hs'P⟩
  have hm := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.oddIdeal_le_comap_inclusion (c := c) (n := n) hs'g
  have e : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) * ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart s'.2⟩ =
      (Subalgebra.inclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart).toRingHom (s' * ⟨_, hs⟩) := Subtype.ext (by
    show (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * s' = s' * single n c
    ring)
  rw [← Ideal.mul_unit_mem_iff_mem _ hu, ← map_mul, e]
  exact Ideal.mem_map_of_mem _ hm

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.OddWeightGenerator
