import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartUnimodular
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.GaussChartCofinality
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.ProductChart

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_eq_eval_div_eval {K : IntermediateField k Ω} {a f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) :
    ∃ P Q : Polynomial Ω, (∀ i, P.coeff i ∈ K) ∧ (∀ i, Q.coeff i ∈ K) ∧ Q.eval a ≠ 0 ∧
      f = P.eval a / Q.eval a := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup (K := K) (S := {a})] at hf
  have hf' : f ∈ K⟮a⟯ := hf
  obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_simple_iff K f).1 hf'
  by_cases h0 : (s.map (algebraMap K Ω)).eval a = 0
  · refine ⟨0, 1, fun i => by simp, fun i => ?_, by simp, ?_⟩
    · rw [Polynomial.coeff_one]; split_ifs <;> simp
    · rw [e, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map, h0]
      simp
  · refine ⟨r.map (algebraMap K Ω), s.map (algebraMap K Ω), fun i => ?_, fun i => ?_, h0, ?_⟩
    · rw [Polynomial.coeff_map]; exact (r.coeff i).2
    · rw [Polynomial.coeff_map]; exact (s.coeff i).2
    · rw [e, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]

theorem isAdaptedMonomial_unit_mul {L : IntermediateField k Ω} {C' : MonomialChart w L} {m e : Ω} (hm : C'.IsAdaptedMonomial m) (he : e ∈ C'.R)
    (he1 : w e = 1) : C'.IsAdaptedMonomial (e * m) := by
  refine ⟨(C'.isMonomial_of_valuation_eq_one he he1).mul hm.1, fun h1 => ?_, fun h1 => ?_⟩
  · rw [map_mul, he1, one_mul] at h1
    exact mul_mem he (hm.2.1 h1)
  · rw [map_mul, he1, one_mul] at h1
    exact MonomialChart.IsMultipleOfFullMonomial.mul_left he (hm.2.2 h1)

theorem mul_pow_eq_laurentMonomial_optionFrame {K : IntermediateField k Ω} (C : MonomialChart w K) (a : Ω) (c e : Ω) (α : Fin C.r → ℤ)
    (hc : c = e * laurentMonomial C.x α) (i : ℕ) :
    c * a ^ i = e * laurentMonomial (optionFrame C a) (fun o => Option.elim o (i : ℤ) α) := by
  rw [hc]
  simp only [laurentMonomial, Fintype.prod_option, optionFrame, Option.elim, zpow_natCast]
  ring

theorem exists_eval_eq_unit_mul_laurentMonomial {K L : IntermediateField k Ω} (C : MonomialChart w K) (C' : MonomialChart w L) {a : Ω} (hG : IsGaussVariable w K a)
    (hCR : C.R ≤ C'.R) (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ K) (hP0 : P.eval a ≠ 0)
    (un : Ω → Ω) (ex : Ω → (Fin C.r → ℤ))
    (hex : ∀ i ∈ P.support, un (P.coeff i) ∈ C.R ∧ w (un (P.coeff i)) = 1 ∧
      P.coeff i = un (P.coeff i) * laurentMonomial C.x (ex (P.coeff i)))
    (hS : ∀ i ∈ P.support, ∀ j ∈ P.support, C'.IsAdaptedMonomial (laurentMonomial (optionFrame C a)
      ((fun o => Option.elim o (i : ℤ) (ex (P.coeff i))) - (fun o => Option.elim o (j : ℤ) (ex (P.coeff j)))))) :
    ∃ i ∈ P.support, ∃ β ∈ C'.R, w β = 1 ∧
      P.eval a = β * un (P.coeff i) * laurentMonomial (optionFrame C a) (fun o => Option.elim o (i : ℤ) (ex (P.coeff i))) := by
  classical
  have ha : a ≠ 0 := hG.1
  have hu0 := optionFrame_ne_zero C ha
  set nn : ℕ → (Option (Fin C.r) → ℤ) := fun i => fun o => Option.elim o (i : ℤ) (ex (P.coeff i)) with hnn
  set T : ℕ → Ω := fun i => P.coeff i * a ^ i with hT
  have hTe : ∀ i ∈ P.support, T i = un (P.coeff i) * laurentMonomial (optionFrame C a) (nn i) := fun i hi =>
    mul_pow_eq_laurentMonomial_optionFrame C a _ _ _ (hex i hi).2.2 i
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Polynomial.support_eq_empty]
    rintro rfl; exact hP0 (by simp)
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image P.support (fun i => w (T i)) hne
  have hT0 : T i0 ≠ 0 := by
    rw [hTe i0 hi0]
    refine mul_ne_zero (fun h => ?_) (laurentMonomial_ne_zero hu0 _)
    have := (hex i0 hi0).2.1; rw [h, map_zero] at this; exact zero_ne_one this
  have heval : P.eval a = ∑ i ∈ P.support, T i := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  set β := ∑ i ∈ P.support, T i / T i0 with hβ
  have hβe : P.eval a = β * T i0 := by
    rw [heval, hβ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (div_mul_cancel₀ _ hT0).symm
  have hratio : ∀ i ∈ P.support, T i / T i0 ∈ C'.R := by
    intro i hi
    have hun0 : un (P.coeff i0) ≠ 0 := fun h => by
      have := (hex i0 hi0).2.1; rw [h, map_zero] at this; exact zero_ne_one this
    have e : T i / T i0 = (un (P.coeff i) / un (P.coeff i0)) * laurentMonomial (optionFrame C a) (nn i - nn i0) := by
      rw [hTe i hi, hTe i0 hi0, sub_eq_add_neg, laurentMonomial_add hu0, laurentMonomial_neg]
      field_simp
    have hunit : un (P.coeff i) / un (P.coeff i0) ∈ C'.R := by
      rw [div_eq_mul_inv]
      exact hCR (mul_mem (hex i hi).1 (C.inv_mem (hex i0 hi0).1 (hex i0 hi0).2.1))
    have hunit1 : w (un (P.coeff i) / un (P.coeff i0)) = 1 := by
      rw [map_div₀, (hex i hi).2.1, (hex i0 hi0).2.1, div_one]
    rw [e]
    refine mul_mem hunit ((hS i hi i0 hi0).2.1 ?_)
    have h1 : w (T i / T i0) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
    rw [e, map_mul, hunit1, one_mul] at h1
    exact h1
  have hβR : β ∈ C'.R := sum_mem fun i hi => hratio i hi
  have hβ1 : w β = 1 := by
    have hwT0 : w (T i0) ≠ 0 := (Valuation.ne_zero_iff w).2 hT0
    have hle : w (P.eval a) ≤ w (T i0) := by
      rw [heval]
      exact Valuation.map_sum_le w fun i hi => hmax i hi
    have hge : w (T i0) ≤ w (P.eval a) := by
      have := hG.2 P hP i0
      rwa [← map_pow, ← map_mul] at this
    have : w (P.eval a) = w β * w (T i0) := by rw [hβe, map_mul]
    have heq : w β * w (T i0) = 1 * w (T i0) := by rw [← this, one_mul]; exact le_antisymm hle hge
    exact mul_right_cancel₀ hwT0 heq
  refine ⟨i0, hi0, β, hβR, hβ1, ?_⟩
  rw [hβe, hTe i0 hi0, mul_assoc]

end Desingularization.SemistableReduction.Charts.GaussChartCofinality
