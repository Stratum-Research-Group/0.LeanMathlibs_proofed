import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ChartDenominators
section

variable {R : Type*} [CommRing R]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.chartDenominators (J : Ideal R) (r : ℕ) (g : R) : Set R := {c | ∃ a ∈ J, ∃ b ∈ J ^ (r - 1), a * b = g * c}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.span_chartDenominators_eq_top (J : Ideal R) (r : ℕ) (hr : 0 < r) (g : R) (hg : g ∈ nonZeroDivisors R)
    (hJ : J ^ r = Ideal.span {g}) : Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.chartDenominators J r g) = ⊤ := by
  have hJr : J ^ r = J * J ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [pow_succ']
  have hle : J * J ^ (r - 1) ≤ Ideal.span {g} * Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.chartDenominators J r g) := by
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    have hab : a * b ∈ Ideal.span {g} := by
      rw [← hJ, hJr]; exact Ideal.mul_mem_mul ha hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hab
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨c, Ideal.subset_span ⟨a, ha, b, hb, by rw [← hc, mul_comm]⟩, by rw [← hc, mul_comm]⟩
  have hgmem : g ∈ J * J ^ (r - 1) := by
    rw [← hJr, hJ]; exact Ideal.mem_span_singleton_self g
  obtain ⟨m, hm, hgm⟩ := Ideal.mem_span_singleton_mul.mp (hle hgmem)
  have hm1 : m = 1 := by
    have h0 : g * (m - 1) = 0 := by rw [mul_sub, hgm, mul_one, sub_self]
    have := (mem_nonZeroDivisors_iff.mp hg).2 (m - 1) (by rw [mul_comm]; exact h0)
    exact sub_eq_zero.mp this
  rw [Ideal.eq_top_iff_one, ← hm1]
  exact hm

variable {S : Type*} [CommRing S] [Algebra R S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.map_eq_span_of_chartDenominators (J : Ideal R) (r : ℕ) (g c a b : R) (hg : g ∈ nonZeroDivisors R)
    (hJ : J ^ r = Ideal.span {g}) (hr : 0 < r) (ha : a ∈ J) (hb : b ∈ J ^ (r - 1)) (hab : a * b = g * c)
    [IsLocalization.Away c S] (hgS : algebraMap R S g ∈ nonZeroDivisors S) :
    J.map (algebraMap R S) = Ideal.span {algebraMap R S a} ∧ algebraMap R S a ∈ nonZeroDivisors S := by
  have hJr : J ^ r = J * J ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [pow_succ']
  have hcu : IsUnit (algebraMap R S c) := IsLocalization.Away.algebraMap_isUnit c
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hxb : x * b ∈ Ideal.span {g} := by rw [← hJ, hJr]; exact Ideal.mul_mem_mul hx hb
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hxb
    have hxc : x * c = a * d := by
      have h0 : g * (x * c - a * d) = 0 := by
        have : g * (x * c) = g * (a * d) := by
          calc g * (x * c) = x * (a * b) := by rw [hab]; ring
            _ = a * (x * b) := by ring
            _ = a * (d * g) := by rw [hd]
            _ = g * (a * d) := by ring
        rw [mul_sub, this, sub_self]
      have := (mem_nonZeroDivisors_iff.mp hg).2 _ (by rw [mul_comm]; exact h0)
      exact sub_eq_zero.mp this
    show algebraMap R S x ∈ Ideal.span {algebraMap R S a}
    rw [Ideal.mem_span_singleton']
    refine ⟨algebraMap R S d * ↑hcu.unit⁻¹, ?_⟩
    have : algebraMap R S x * algebraMap R S c = algebraMap R S d * algebraMap R S a := by
      rw [← map_mul, ← map_mul, hxc, mul_comm]
    calc algebraMap R S d * ↑hcu.unit⁻¹ * algebraMap R S a
        = algebraMap R S d * algebraMap R S a * ↑hcu.unit⁻¹ := by ring
      _ = algebraMap R S x * algebraMap R S c * ↑hcu.unit⁻¹ := by rw [this]
      _ = algebraMap R S x := by
        rw [mul_assoc, hcu.mul_val_inv, mul_one]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ha
  · have key : ∀ y : S, y * algebraMap R S a = 0 → y = 0 := by
      intro y hy
      have h1 : y * algebraMap R S g * algebraMap R S c = 0 := by
        rw [mul_assoc, ← map_mul, ← hab, map_mul, ← mul_assoc, hy, zero_mul]
      have h2 : y * algebraMap R S g = 0 := hcu.mul_left_eq_zero.mp h1
      exact (mem_nonZeroDivisors_iff.mp hgS).2 y h2
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun y hy => key y (by rw [mul_comm]; exact hy), key⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ChartDenominators
