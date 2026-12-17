import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace HasseDerivativeSubring
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem zpow_mem {K : IntermediateField k Ω} {C : MonomialChart w K} {A : Subalgebra (valuationRing k w) Ω} {z : Ω} (hz : z ∈ A)
    (hm : C.monomial z) (n : ℤ) : C.HasDenominatorsIn A (z ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    exact MonomialChart.HasDenominatorsIn.of_mem (pow_mem hz m)
  · rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    exact MonomialChart.HasDenominatorsIn.div (MonomialChart.HasDenominatorsIn.of_mem A.one_mem) (MonomialChart.HasDenominatorsIn.of_mem (pow_mem hz m)) (hm.pow m)

theorem monomial_mem {K : IntermediateField k Ω} {C : MonomialChart w K} {A : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι]
    {x : ι → Ω} (hx : ∀ i, x i ∈ A) (hm : ∀ i, C.monomial (x i)) (a : ι → ℤ) : C.HasDenominatorsIn A (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a) := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_denominatorAlgebra C A
  exact (hD _).1 (prod_mem fun i _ => (hD _).2 (zpow_mem (hx i) (hm i) (a i)))

theorem const_mem {K : IntermediateField k Ω} {C : MonomialChart w K} (A : Subalgebra (valuationRing k w) Ω) (γ : k) :
    C.HasDenominatorsIn A (algebraMap k Ω γ) := by
  by_cases h : w (algebraMap k Ω γ) ≤ 1
  · exact MonomialChart.HasDenominatorsIn.of_mem (ValuationSubringAdjoin.algebraMap_mem_of_le A h)
  · have hγ : γ ≠ 0 := by
      rintro rfl
      simp at h
    have h' : w (algebraMap k Ω γ⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
    refine ⟨algebraMap k Ω γ⁻¹, ValuationSubringAdjoin.algebraMap_mem_of_le A h', C.isMonomial_const (inv_ne_zero hγ), ?_⟩
    rw [← map_mul, mul_inv_cancel₀ hγ, map_one]
    exact A.one_mem

theorem monotone_monomial {K : IntermediateField k Ω} {C : MonomialChart w K} {ι : Type} [Fintype ι] {x : ι → Ω}
    (hm : ∀ i, C.monomial (x i)) (a : ι → ℤ) : C.monomial (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a) :=
  MonomialChart.monomial.prod _ fun i _ => (hm i).zpow _

theorem eval_mem_sub {R : Subalgebra (valuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ R) {z : Ω}
    (hz : z ∈ R) : P.eval z ∈ R := by
  rw [eval_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (hP n) (pow_mem hz n)

theorem coeff_hasseDeriv_mem_sub {R : Subalgebra (valuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ R)
    (m n : ℕ) : (hasseDeriv m P).coeff n ∈ R := by
  rw [hasseDeriv_coeff]
  exact mul_mem (natCast_mem R _) (hP _)

theorem coeff_derivative_mem_sub {R : Subalgebra (valuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ R)
    (n : ℕ) : (derivative P).coeff n ∈ R := by
  rw [coeff_derivative]
  exact mul_mem (hP _) (add_mem (natCast_mem R _) (one_mem R))

theorem hasseDeriv_mem_sub {K : IntermediateField k Ω} {C : MonomialChart w K} {X E D r μ : Ω} (hX : X ∈ C.R) (hE : E ∈ C.R)
    (hD : D ∈ C.R) (hD1 : w D = 1) (hr : r ∈ C.R) (hμ : C.IsContainedInFull μ) (hXe : X = μ * r) (hX1 : w X < 1)
    (j : ℕ) : C.IsContainedInFull (X ^ (j + 1) * E / D) ∧ w (X ^ (j + 1) * E / D) < 1 := by
  constructor
  · have e : X ^ (j + 1) * E / D = (X ^ j * E * D⁻¹ * r) * μ := by
      have e' : X ^ (j + 1) * E / D = X ^ j * E * D⁻¹ * X := by
        rw [pow_succ, div_eq_mul_inv]
        ring
      rw [e']
      nth_rw 2 [hXe]
      ring
    rw [e]
    exact MonomialChart.IsContainedInFull.mul_left (mul_mem (mul_mem (mul_mem (pow_mem hX j) hE) (C.inv_mem hD hD1)) hr) hμ
  · rw [map_div₀, hD1, div_one, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (C.le_one hE)) (pow_lt_one₀ zero_le hX1 (by omega))

end HasseDerivativeSubring

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
