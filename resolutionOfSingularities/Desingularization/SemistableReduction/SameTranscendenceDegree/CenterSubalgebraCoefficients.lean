import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
import Desingularization.SemistableReduction.SameTranscendenceDegree.RootCountAndDescentPrinciples
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.ChartDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_mem_of_coeff_mem (E : IntermediateField k Ω) {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ E) {x : Ω}
    (hx : x ∈ E) : P.eval x ∈ E := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem coeff_derivative_mem_of_coeff_mem (E : IntermediateField k Ω) {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ E) :
    ∀ n, (derivative P).coeff n ∈ E := fun n => by
  rw [coeff_derivative]
  exact mul_mem (hP _) (add_mem (_root_.natCast_mem _ _) (one_mem _))

theorem coeff_hasseDeriv_mem_of_coeff_mem (E : IntermediateField k Ω) {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ E) (i : ℕ) :
    ∀ n, (hasseDeriv i P).coeff n ∈ E := fun n => by
  rw [hasseDeriv_coeff]
  exact mul_mem (_root_.natCast_mem _ _) (hP _)

theorem exists_ne_zero_mul_coeff_mem_of_isAffineModel {l : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel w l A)
    (f : Polynomial Ω) (hf : ∀ i, f.coeff i ∈ l) : ∃ d ∈ A, d ≠ 0 ∧ ∀ i, d * f.coeff i ∈ A := by
  classical
  have hden : ∀ i, ∃ h ∈ A, h ≠ 0 ∧ f.coeff i * h ∈ A := by
    intro i
    by_cases h0 : f.coeff i = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [h0, zero_mul]; exact zero_mem _⟩
    obtain ⟨g, hg, h, hh, he⟩ := (hA.2.2 _).1 (hf i)
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [div_zero] at he
      exact h0 he
    exact ⟨h, hh, hh0, by rw [he, div_mul_cancel₀ _ hh0]; exact hg⟩
  choose h hA' h0 hm using hden
  refine ⟨∏ i ∈ Finset.range (f.natDegree + 1), h i, Subalgebra.prod_mem _ fun i _ => hA' i,
    Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun i => ?_⟩
  by_cases hi : i ∈ Finset.range (f.natDegree + 1)
  · rw [← Finset.mul_prod_erase _ _ hi]
    have e : h i * (∏ j ∈ (Finset.range (f.natDegree + 1)).erase i, h j) * f.coeff i =
        (∏ j ∈ (Finset.range (f.natDegree + 1)).erase i, h j) * (f.coeff i * h i) := by ring
    rw [e]
    exact mul_mem (Subalgebra.prod_mem _ fun j _ => hA' j) (hm i)
  · rw [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact zero_mem _

theorem pow_mul_div_lt_one_of_mul_pow_le {β ρ x y : ℝ≥0} (hβ : β < ρ) {n : ℕ} (hn : n ≠ 0) (hx : 0 < x) (hy : 0 < y)
    (h : x * ρ ^ n ≤ y) : β ^ n * x / y < 1 := by
  rw [div_lt_one hy]
  calc β ^ n * x < ρ ^ n * x := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hβ zero_le hn) hx
    _ = x * ρ ^ n := mul_comm _ _
    _ ≤ y := h

theorem centerSubalgebra_le_localRing {K : IntermediateField k Ω} (C : MonomialChart w K) {B : Subalgebra k Ω} (hB : B ≤ C.R) :
    localizationAtCenterSubalgebra w B ≤ C.R := by
  intro x hx
  obtain ⟨g, hg, g', hg', h1, rfl⟩ := (show x ∈ localizationSetAtCenter w B from hx)
  rw [div_eq_mul_inv]
  exact mul_mem (hB hg) (C.inv_mem (hB hg') h1)

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ localizationAtCenterSubalgebra w B := fun x hx =>
  (show x ∈ localizationSetAtCenter w B from ⟨x, hx, 1, one_mem _, map_one w, (div_one x).symm⟩)

end Desingularization.SemistableReduction.GoodCharts.ChartDescent
