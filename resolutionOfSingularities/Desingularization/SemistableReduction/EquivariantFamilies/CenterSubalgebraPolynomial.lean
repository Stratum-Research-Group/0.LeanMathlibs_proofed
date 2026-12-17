import Desingularization.SemistableReduction.EquivariantFamilies.HenselianRepresentationProperties
import Desingularization.SemistableReduction.StableCharts.HenselRoots
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
import Desingularization.SemistableReduction.StableCharts.LocalizationAtCenterValuation
import Desingularization.SemistableReduction.ChartsOfValuations.LocalizationAtCenter
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentableSubalgebra
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem idealNormLtOne_eq_normLtOneIdeal (A : Subalgebra k Ω) : HenselianRepresentation.idealNormLtOne A = LocalHenselianPoint.normLtOneIdeal A := rfl

theorem exists_map_eq_of_coeff_mem (A : Subalgebra k Ω) (G : Polynomial Ω) (h : ∀ n, G.coeff n ∈ A) :
    ∃ GA : Polynomial A, GA.map (algebraMap A Ω) = G :=
  (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem coe_eval_eq_eval_map (A : Subalgebra k Ω) (Q : Polynomial A) (x : A) :
    ((Q.eval x : A) : Ω) = (Q.map (algebraMap A Ω)).eval (x : Ω) := by
  rw [eval_map]
  exact (eval₂_at_apply (algebraMap A Ω) x).symm

theorem coeff_mem_of_coeffs_mem (A : Subalgebra k Ω) (Q : Polynomial Ω) (h : ∀ c ∈ Q.coeffs, c ∈ A) (n : ℕ) :
    Q.coeff n ∈ A := by
  by_cases h0 : Q.coeff n = 0
  · rw [h0]; exact zero_mem _
  · exact h _ (coeff_mem_coeffs h0)

theorem eval_mem_of_coeff_mem (A : Subalgebra k Ω) (Q : Polynomial Ω) (hQ : ∀ n, Q.coeff n ∈ A) {x : Ω} (hx : x ∈ A) :
    Q.eval x ∈ A := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => mul_mem (hQ i) (pow_mem hx _)

theorem derivative_coeff_mem (A : Subalgebra k Ω) (Q : Polynomial Ω) (hQ : ∀ n, Q.coeff n ∈ A) (n : ℕ) :
    (derivative Q).coeff n ∈ A := by
  rw [coeff_derivative]
  exact mul_mem (hQ _) (add_mem (Subalgebra.natCast_mem A n) (one_mem A))

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem norm_pow_sub_pow_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)) h
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy) ih

theorem norm_eval_sub_eval_lt_one (Q : Polynomial Ω) (hQ : ∀ n, ‖Q.coeff n‖ ≤ 1) {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖x - y‖ < 1) : ‖Q.eval x - Q.eval y‖ < 1 := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_one _ _ fun i _ => ?_
  rw [← mul_sub, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hQ i)) (norm_pow_sub_pow_lt_one hx hy h i)

theorem isHenselianFunctionWithResidue_eval₂ {A : Type u} [CommRing A] {I : Ideal A} {f : (A →+* Ω) → Ω} {a : A}
    (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a) (Q : Polynomial A) : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => Q.eval₂ π (f π)) (Q.eval a) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval₂_add, eval_add] using Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hp hq
  | monomial n c =>
    have hpow : ∀ m : ℕ, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => (f π) ^ m) (a ^ m) := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero]
        exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply 1) (fun π _ => by simp)
      | succ m ih => simpa only [pow_succ] using Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul ih hf
    simpa only [eval₂_monomial, eval_monomial] using Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply c) (hpow n)

theorem norm_le_one_of_mem_centerSubalgebra {B : Subalgebra k Ω} (hB : ∀ f ∈ B, ‖f‖ ≤ 1) : ∀ f ∈ localizationAtCenterSubalgebra (normValuation Ω) B, ‖f‖ ≤ 1 :=
  fun _ hf => LocalHenselianPoint.normValuation_le_one_iff.1 (LocalizationAtCenterValuation.valuation_le_one_of_mem_localizationAtCenter (fun g hg => LocalHenselianPoint.normValuation_le_one_iff.2 (hB g hg)) hf)

theorem inv_mem_centerSubalgebra {B : Subalgebra k Ω} {f : Ω} (hf : f ∈ localizationAtCenterSubalgebra (normValuation Ω) B) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ localizationAtCenterSubalgebra (normValuation Ω) B := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hf
  have hh1 : ‖h‖ = 1 := LocalHenselianPoint.normValuation_eq_one_iff.1 hw
  have hg1 : ‖g‖ = 1 := by rw [norm_div, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, LocalHenselianPoint.normValuation_eq_one_iff.2 hg1, inv_div _ _⟩

end Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentableSubalgebra
