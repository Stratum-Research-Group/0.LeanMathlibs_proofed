import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealOperations
import Mathlib
noncomputable section
open scoped BigOperators
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Polynomial
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def reesAlgebraPolynomial (vk : Valuation k NNReal) (t0 S : Set K) : Subalgebra vk.integer K[X] :=
  Algebra.adjoin vk.integer (C '' t0 ∪ (fun s => C s * X) '' S)

theorem C_mem_reesAlgebraPolynomial {A : Subalgebra vk.integer K} {t0 S : Set K} (ht : Algebra.adjoin vk.integer t0 = A) {a : K} (ha : a ∈ A) :
    C a ∈ reesAlgebraPolynomial vk t0 S := by
  rw [← ht] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  | algebraMap r => rw [← Polynomial.algebraMap_apply]; exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [C_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [C_mul]; exact mul_mem hx hy

theorem C_mul_X_mem_reesAlgebraPolynomial {A : Subalgebra vk.integer K} {t0 S : Set K} (ht : Algebra.adjoin vk.integer t0 = A) {z : K}
    (hz : z ∈ Submodule.span A S) : C z * X ∈ reesAlgebraPolynomial vk t0 S := by
  induction hz using Submodule.span_induction with
  | mem s hs => exact Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)
  | zero => rw [C_0, zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [C_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    show C ((a : K) * x) * X ∈ _
    rw [C_mul, mul_assoc]; exact mul_mem (C_mem_reesAlgebraPolynomial ht a.2) hx

theorem C_mul_X_pow_mem_reesAlgebraPolynomial {A : Subalgebra vk.integer K} {t0 S : Set K} (ht : Algebra.adjoin vk.integer t0 = A) :
    ∀ j : ℕ, ∀ x ∈ (Submodule.span A S) ^ j, C x * X ^ j ∈ reesAlgebraPolynomial vk t0 S
  | 0 => by
    intro x hx
    rw [pow_zero] at hx
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hx
    rw [pow_zero, mul_one]; exact C_mem_reesAlgebraPolynomial ht a.2
  | j + 1 => by
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun x x' hx hx' => ?_)
    · have : C (y * z) * X ^ (j + 1) = (C y * X ^ j) * (C z * X) := by rw [C_mul, pow_succ]; ring
      rw [this]; exact mul_mem (C_mul_X_pow_mem_reesAlgebraPolynomial ht j y hy) (C_mul_X_mem_reesAlgebraPolynomial ht hz)
    · rw [C_add, add_mul]; exact add_mem hx hx'

theorem coeff_mem_span_pow_of_mem_reesAlgebraPolynomial {A : Subalgebra vk.integer K} {t0 S : Set K} (ht : Algebra.adjoin vk.integer t0 = A) {b : K[X]}
    (hb : b ∈ reesAlgebraPolynomial vk t0 S) : ∀ j, b.coeff j ∈ (Submodule.span A S) ^ j := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨s, hs, rfl⟩
    · intro j
      rw [coeff_C]
      split_ifs with h
      · subst h
        have haA : a ∈ A := by rw [← ht]; exact Algebra.subset_adjoin ha
        rw [pow_zero]; exact Submodule.mem_one.2 ⟨⟨a, haA⟩, rfl⟩
      · exact zero_mem _
    · intro j
      rw [coeff_C_mul_X]
      split_ifs with h
      · subst h; rw [pow_one]; exact Submodule.subset_span hs
      · exact zero_mem _
  | algebraMap r =>
    intro j
    rw [Polynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · subst h; rw [pow_zero]; exact Submodule.mem_one.2 ⟨algebraMap vk.integer A r, rfl⟩
    · exact zero_mem _
  | add x y _ _ hx hy => intro j; rw [coeff_add]; exact add_mem (hx j) (hy j)
  | mul x y _ _ hx hy =>
    intro j
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    exact Submodule.mul_mem_mul (hx p.1) (hy p.2)

theorem mem_integralClosureIdeal_iff_isIntegral_reesAlgebraPolynomial (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {t0 S : Set K}
    (ht : Algebra.adjoin vk.integer t0 = A) (hSA : S ⊆ A) {f : K} :
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S ↔ IsIntegral (reesAlgebraPolynomial vk t0 S) (C f * X) := by
  have hcoe : ∀ b : reesAlgebraPolynomial vk t0 S, algebraMap (reesAlgebraPolynomial vk t0 S) K[X] b = b := fun _ => rfl
  constructor
  · rintro ⟨n, c, hn, hc, heq⟩
    have hmem : ∀ i : Fin n, C (c (n - i)) * X ^ (n - (i : ℕ)) ∈ reesAlgebraPolynomial vk t0 S := fun i => C_mul_X_pow_mem_reesAlgebraPolynomial ht _ _ (hc _)
    refine ⟨X ^ n + ∑ i : Fin n, Polynomial.C (⟨_, hmem i⟩ : reesAlgebraPolynomial vk t0 S) * X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, hcoe]
    have key : ∀ i ∈ Finset.range n, C (c (n - i)) * X ^ (n - i) * (C f * X) ^ i = C (c (n - i) * f ^ i) * X ^ n := by
      intro i hi
      rw [mul_pow, ← C_pow, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hi).le, ← C_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (c (n - i)) * X ^ (n - i) * (C f * X) ^ i) n, Finset.sum_congr rfl key,
      ← Finset.sum_mul, mul_pow, ← C_pow, ← map_sum C, ← add_mul, ← C_add, heq, C_0, zero_mul]
  · rintro ⟨P, hPm, hP0⟩
    have hn : 0 < P.natDegree := by
      by_contra h
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm (by omega)
      rw [hP1, eval₂_one] at hP0; exact one_ne_zero hP0
    refine ⟨P.natDegree, fun j => if j ≤ P.natDegree then ((P.coeff (P.natDegree - j) : reesAlgebraPolynomial vk t0 S) : K[X]).coeff j else 0,
      hn, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact coeff_mem_span_pow_of_mem_reesAlgebraPolynomial ht (P.coeff (P.natDegree - j)).2 j
      · exact zero_mem _
    · have h := congrArg (fun q : K[X] => q.coeff P.natDegree) hP0
      rw [eval₂_eq_sum_range, finsetSum_coeff, coeff_zero, Finset.sum_range_succ] at h
      simp only [hcoe] at h
      convert h using 1
      rw [add_comm (f ^ P.natDegree)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        dsimp only
        rw [if_pos (Nat.sub_le _ _), Nat.sub_sub_self hi'.le, mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow', if_pos hi'.le,
          coeff_mul_C]
      · rw [hPm.coeff_natDegree, OneMemClass.coe_one, one_mul, mul_pow, ← C_pow, coeff_C_mul_X_pow, if_pos rfl]
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras
