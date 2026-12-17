import Desingularization.SemistableReduction.AdditivePolynomials.UnitBallPoints
import Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicPrincipalPartNorm
open Finset MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent

lemma norm_sum_lt_of_forall_lt {E : Type u} [NormedField E] [IsUltrametricDist E] {ι : Type*} (s : Finset ι)
    (f : ι → E) (M : ℝ) (hM : 0 < M) (h : ∀ i ∈ s, ‖f i‖ < M) : ‖∑ i ∈ s, f i‖ < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi)))

lemma norm_le_one_of_norm_additivePolyEval_le_one {p : ℕ} (hp : 1 < p) {κ E : Type u} [Field κ] [NormedField E] [IsUltrametricDist E]
    [Algebra κ E] {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (hφ : ∀ c, ‖algebraMap κ E c‖ ≤ 1)
    (hAN : ∀ (y : Fin r → E) l₀, ‖y l₀‖ ^ p ^ d l₀ ≤
      ‖∑ l, algebraMap κ E (α l (d l)) * y l ^ p ^ d l‖)
    (y : Fin r → E) (hy : ‖additivePolyEval p d α y‖ ≤ 1) : ∀ l, ‖y l‖ ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨l₁, hl₁⟩ := hcon
  set P := ∑ l, algebraMap κ E (α l (d l)) * y l ^ p ^ d l with hPdef
  set R := ∑ l, ∑ i ∈ range (d l), algebraMap κ E (α l i) * y l ^ p ^ i with hRdef
  have hs : additivePolyEval p d α y = R + P := by
    simp only [additivePolyEval, R, P, ← sum_add_distrib, sum_range_succ]
  have hP1 : 1 < ‖P‖ :=
    lt_of_lt_of_le (one_lt_pow₀ hl₁ (pow_ne_zero _ (by omega))) (hAN y l₁)
  have hR : ‖R‖ < ‖P‖ := by
    refine norm_sum_lt_of_forall_lt _ _ _ (by linarith) fun l _ => norm_sum_lt_of_forall_lt _ _ _ (by linarith) fun i hi => ?_
    have ht : ‖algebraMap κ E (α l i) * y l ^ p ^ i‖ ≤ ‖y l‖ ^ p ^ i := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hφ _)
    refine lt_of_le_of_lt ht ?_
    by_cases hyl : ‖y l‖ ≤ 1
    · exact lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) hyl) hP1
    · push_neg at hyl
      exact lt_of_lt_of_le (pow_lt_pow_right₀ hyl (Nat.pow_lt_pow_right hp (mem_range.mp hi)))
        (hAN y l)
  have hRP : ‖R + P‖ = ‖P‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hR.ne, max_eq_right hR.le]
  rw [hs, hRP] at hy
  linarith

end Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicSystemDescent
