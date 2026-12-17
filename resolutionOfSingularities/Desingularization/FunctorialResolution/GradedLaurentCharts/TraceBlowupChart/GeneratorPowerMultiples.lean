import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ExtendedIdeal
import Desingularization.FunctorialResolution.GradedLaurentCharts.TwoOddParameters
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.GeneratorPowerMultiples
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) (e : ℕ) (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop :=
  ∃ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n, z = (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ e * y

variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_zero (e : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e 0 :=
  ⟨0, Subalgebra.zero_mem _, by rw [mul_zero]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_add {e : ℕ} {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e x) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e y) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, Subalgebra.add_mem _ ha hb, by rw [mul_add]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_mul_left {e : ℕ} {a x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ha : a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e x) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e (a * x) := by
  obtain ⟨b, hb, rfl⟩ := hx
  exact ⟨a * b, Subalgebra.mul_mem _ ha hb, by ring⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_two_mul {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 1 x) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 1 y) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 2 (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, Subalgebra.mul_mem _ ha hb, by ring⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_sum {e : ℕ} {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (h : ∀ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e (f i)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n e) (fun _ _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_add) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_zero e) h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_one_of_two (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 2 x) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 1 x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨single n c * a, Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs) ha, by ring⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_of_mem_traceIdeal (hc : c ≠ 0) {t : R} (ht : t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 1 (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mul_monomialInverse_mem ht, by
    rw [pow_one, mul_comm (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), ← mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_mul]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_mul_eq_sum (b x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (w : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (b * x) w = ∑ v ∈ x.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component b (w - v) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x v := by
  conv_lhs => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components x]
  rw [Finset.mul_sum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum]
  exact Finset.sum_congr rfl (fun v _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous b (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component x v) v (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component x v) w)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_of_isHomogeneousOfDegree {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {m : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree z m) (w : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component z w = if w = m then z else 0 := by
  split_ifs with h
  · rw [h]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous z m hz).symm
  · unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coeff_eq_zero_of_homogeneous hz h, single_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_one_component_of_odd (hc : c ≠ 0) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (a : R) {q : Fin r → ℤ} (hq : Odd (q D)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) q) :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_of_mem_traceIdeal (t := ⟨_, hR a a.2 q⟩) hc
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_le_traceIdeal D R (Ideal.subset_span ⟨q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ _, hq⟩))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_isMultipleOfGeneratorPow_of_mem_oddIdeal (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {x : R}
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R) :
    (∀ w, Even (w D) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) w)) ∧
      (∀ w, Odd (w D) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.IsMultipleOfGeneratorPow D R c n 1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) w)) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨mz, hmz, hodd⟩ := hz
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have hne : w ≠ mz := fun h => Int.not_even_iff_odd.2 hodd (h ▸ hw)
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_of_isHomogeneousOfDegree hmz, if_neg hne]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_zero 2
    · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_of_isHomogeneousOfDegree hmz]
      split_ifs
      · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_of_mem_traceIdeal hc (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_le_traceIdeal D R (Ideal.subset_span ⟨mz, hmz, hodd⟩))
      · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_zero 1
  | zero => exact ⟨fun w _ => by rw [ZeroMemClass.coe_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_zero 2,
      fun w _ => by rw [ZeroMemClass.coe_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_zero 1⟩
  | add x y _ _ hx hy =>
    exact ⟨fun w hw => by rw [AddMemClass.coe_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_add (hx.1 w hw) (hy.1 w hw),
      fun w hw => by rw [AddMemClass.coe_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_add (hx.2 w hw) (hy.2 w hw)⟩
  | smul a x _ hx =>
    have hcoe : ((a • x : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x := rfl
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rw [hcoe, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_mul_eq_sum]
      refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_sum _ _ (fun v _ => ?_)
      by_cases hv : Even (v D)
      · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_mul_left (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart (hR a a.2 _)) (hx.1 v hv)
      · have hv' : Odd (v D) := Int.not_even_iff_odd.1 hv
        have hwv : Odd ((w - v) D) := by rw [Pi.sub_apply]; exact hw.sub_odd hv'
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_two_mul (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_one_component_of_odd hc hR a hwv) (hx.2 v hv')
    · rw [hcoe, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.component_mul_eq_sum]
      refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_sum _ _ (fun v _ => ?_)
      by_cases hv : Even (v D)
      · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_mul_left (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart (hR a a.2 _)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_one_of_two hs (hx.1 v hv))
      · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isMultipleOfGeneratorPow_mul_left (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart (hR a a.2 _)) (hx.2 v (Int.not_even_iff_odd.1 hv))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.GeneratorPowerMultiples
