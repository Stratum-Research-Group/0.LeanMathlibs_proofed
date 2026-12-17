import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.GeneratorPowerMultiples
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.LocalDivisibility
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop :=
  ∃ s w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n, s ∉ P ∧ (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y = (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)

variable {P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.one_notMem_prime [hP : P.IsPrime] : (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∉ P := by
  intro h
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_zero [P.IsPrime] : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P 0 := ⟨1, 0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.one_notMem_prime, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_of_isMultipleOfGeneratorPow [P.IsPrime] {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 1 y) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P y := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨1, ⟨w, hw⟩, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.one_notMem_prime, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_add [hP : P.IsPrime] {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P x) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P y) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P (x + y) := by
  obtain ⟨s1, w1, h1, e1⟩ := hx
  obtain ⟨s2, w2, h2, e2⟩ := hy
  refine ⟨s1 * s2, s2 * w1 + s1 * w2, fun h => (hP.mem_or_mem h).elim h1 h2, ?_⟩
  simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
  linear_combination (s2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * e1 + (s1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * e2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_mul_left {a y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ha : a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P y) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P (a * y) := by
  obtain ⟨s, w, hs, e⟩ := hy
  refine ⟨s, ⟨a, ha⟩ * w, hs, ?_⟩
  simp only [MulMemClass.coe_mul]
  linear_combination a * e

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_sum [P.IsPrime] {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (h : ∀ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P (f i)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P) (fun _ _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_add) _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_zero h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.algebraMap_mem_span_generator_of_isLocallyDivisible [P.IsPrime] (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    algebraMap _ (Localization.AtPrime P) y ∈
      Ideal.span {algebraMap _ (Localization.AtPrime P) (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)} := by
  obtain ⟨s, w, hsP, he⟩ := h
  have hu : IsUnit (algebraMap _ (Localization.AtPrime P) s) :=
    IsLocalization.map_units (M := P.primeCompl) _ ⟨s, hsP⟩
  have e : y * s = ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ * w := Subtype.ext (by
    simp only [MulMemClass.coe_mul]; rw [mul_comm]; exact he)
  rw [← Ideal.mul_unit_mem_iff_mem _ hu, ← map_mul, e, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_component_of_odd [P.IsPrime] (hc : c ≠ 0) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n))
    (hn : Odd (n D))
    (H3 : ∀ t : R, t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R → ∀ w, Even (w D) →
      ∃ s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n, s ∉ P ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 2 ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) w))
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) : ∀ m, Odd (m D) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsLocallyDivisible P (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component y m) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨t, ht, rfl⟩
    · intro m hm
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_of_isMultipleOfGeneratorPow (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_one_component_of_odd hc hR ⟨x, hx⟩ hm)
    · intro m hm
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse_homogeneous c n) m]
      have hw : Even ((m - -n) D) := by
        have e : (m - -n) D = m D + n D := by simp [Pi.sub_apply]
        rw [e]
        exact hm.add_odd hn
      obtain ⟨s, hsP, y, hy, he⟩ := H3 t ht _ hw
      refine ⟨s, ⟨y, hy⟩, hsP, ?_⟩
      calc (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m - -n) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n)
          = ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m - -n)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n := by ring
        _ = single n c * y * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) := by rw [he]; ring
        _ = single n c * y := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, mul_one]
  | algebraMap a =>
    intro m hm
    have hm0 : m ≠ 0 := fun h => by rw [h] at hm; simp at hm
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_laurent, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_of_isHomogeneousOfDegree (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single _ _), if_neg hm0]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_zero
  | add x y _ _ hx hy =>
    intro m hm
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_add (hx m hm) (hy m hm)
  | mul x y hxm hym hx hy =>
    intro m hm
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_mul_eq_sum]
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_sum _ _ (fun v _ => ?_)
    by_cases hv : Even (v D)
    · have hmv : Odd ((m - v) D) := by
        rw [Pi.sub_apply]
        exact hm.sub_even hv
      rw [mul_comm]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_mul_left (hC y hym v) (hx _ hmv)
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isLocallyDivisible_mul_left (hC x hxm (m - v)) (hy v (Int.not_even_iff_odd.1 hv))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.LocalDivisibility
