import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
open MvPolynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundaryMonomials
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mvPolynomial_aeval_eq_of_mem_adjoin {E : IntermediateField k K} {σ : Type*} (y : σ → K) {z : K}
    (hz : z ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y)) : ∃ Q : MvPolynomial σ E, aeval y Q = z := by
  have : Algebra.adjoin k ((E : Set K) ∪ Set.range y) ≤ ((aeval (R := E) y).restrictScalars k).range := by
    rw [Algebra.adjoin_le_iff]
    rintro w (hw | ⟨i, rfl⟩)
    · exact ⟨C ⟨w, hw⟩, by simp⟩
    · exact ⟨X i, by simp⟩
  obtain ⟨Q, hQ⟩ := this hz
  exact ⟨Q, hQ⟩

theorem linearIndependent_adjoin_of_algebraicIndependent {A E : IntermediateField k K} (hEA : E ≤ A) {σ : Type*} {y : σ → K}
    (hy : AlgebraicIndependent A y) {ι : Type*} [Fintype ι] {a : ι → K} (ha : ∀ i, a i ∈ A)
    (hli : ∀ c : ι → K, (∀ i, c i ∈ E) → ∑ i, c i * a i = 0 → ∀ i, c i = 0)
    (c : ι → K) (hc : ∀ i, c i ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y)) (h0 : ∑ i, c i * a i = 0) :
    ∀ i, c i = 0 := by
  choose Q hQ using fun i => exists_mvPolynomial_aeval_eq_of_mem_adjoin y (hc i)
  let ι' : E →+* A := (IntermediateField.inclusion hEA).toRingHom
  set R : MvPolynomial σ A := ∑ i, C ⟨a i, ha i⟩ * map ι' (Q i) with hRdef
  have hcomp : (algebraMap A K).comp ι' = algebraMap E K := by ext; rfl
  have hR : aeval y R = 0 := by
    rw [← h0, hRdef, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_def, eval₂_map, hcomp, ← aeval_def, hQ, mul_comm]
    rfl
  have hR0 : R = 0 := (injective_iff_map_eq_zero _).1 hy R hR
  have hcoef : ∀ m i, (((Q i).coeff m : E) : K) = 0 := by
    intro m
    apply hli (fun i => (((Q i).coeff m : E) : K)) (fun i => ((Q i).coeff m).2)
    have := congrArg (fun P => ((P.coeff m : A) : K)) hR0
    simp only [hRdef, coeff_sum, coeff_C_mul, coeff_map, MvPolynomial.coeff_zero_apply, IntermediateField.coe_sum,
      IntermediateField.coe_mul, IntermediateField.coe_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  intro i
  have : Q i = 0 := by
    ext m
    rw [MvPolynomial.coeff_zero_apply]
    exact_mod_cast hcoef m i
  rw [← hQ i, this, map_zero]

theorem exists_eq_div_of_mem_adjoin {S : Set K} {z : K} (hz : z ∈ IntermediateField.adjoin k S) :
    ∃ r ∈ Algebra.adjoin k S, ∃ q ∈ Algebra.adjoin k S, q ≠ 0 ∧ z = r / q := by
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  by_cases h : q = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h]⟩
  · exact ⟨r, hr, q, hq, h, rfl⟩

theorem eq_zero_of_sum_mul_eq_zero_of_algebraicIndependent {A E : IntermediateField k K} (hEA : E ≤ A) {σ : Type*} {y : σ → K}
    (hy : AlgebraicIndependent A y) {ι : Type*} [Fintype ι] {a : ι → K} (ha : ∀ i, a i ∈ A)
    (hli : ∀ c : ι → K, (∀ i, c i ∈ E) → ∑ i, c i * a i = 0 → ∀ i, c i = 0)
    (c : ι → K) (hc : ∀ i, c i ∈ IntermediateField.adjoin k ((E : Set K) ∪ Set.range y))
    (h0 : ∑ i, c i * a i = 0) : ∀ i, c i = 0 := by
  classical
  choose r hr q hq hq0 hcq using fun i => exists_eq_div_of_mem_adjoin (hc i)
  have hD : ∏ i, q i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hq0 i
  have hmem : ∀ i, c i * ∏ j, q j ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y) := by
    intro i
    have : c i * ∏ j, q j = r i * ∏ j ∈ Finset.univ.erase i, q j := by
      rw [hcq i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      field_simp [hq0 i]
    rw [this]
    exact Subalgebra.mul_mem _ (hr i) (Subalgebra.prod_mem _ fun j _ => hq j)
  have h0' : ∑ i, c i * (∏ j, q j) * a i = 0 := by
    calc ∑ i, c i * (∏ j, q j) * a i = (∏ j, q j) * ∑ i, c i * a i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  have := linearIndependent_adjoin_of_algebraicIndependent hEA hy ha hli (fun i => c i * ∏ j, q j) hmem h0'
  intro i
  exact (mul_eq_zero.1 (this i)).resolve_right hD

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundaryMonomials
