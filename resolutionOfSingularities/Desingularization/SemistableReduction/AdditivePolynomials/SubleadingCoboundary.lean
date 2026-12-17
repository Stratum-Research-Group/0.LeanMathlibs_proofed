import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.AdditivePolynomials.AdditivityDefectFrobeniusRoots
import Desingularization.SemistableReduction.AdditivePolynomials.AnisotropicKernelConstancy
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {r : ℕ}

noncomputable def subLeadingCoboundary (p : ℕ) (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (e : Fin r → κ)
    (N : ℕ) (l : Fin r) : MvPolynomial (Fin 2) κ :=
  f l - C (e l) * additivityDefectPow κ (N / p ^ d l)

variable (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (e : Fin r → κ) (N : ℕ)

lemma constantCoeff_subLeadingCoboundary (h0 : ∀ l, constantCoeff (f l) = 0)
    (hE : ∀ l, e l ≠ 0 → p ^ d l * (N / p ^ d l) = N ∧ 1 ≤ N / p ^ d l) (l : Fin r) :
    constantCoeff (subLeadingCoboundary p d f e N l) = 0 := by
  unfold subLeadingCoboundary
  by_cases he : e l = 0
  · simp [he, h0 l]
  · rw [map_sub, map_mul, constantCoeff_additivityDefectPow _ (hE l he).2, h0 l, mul_zero, sub_zero]

lemma coeff_subLeadingCoboundary_eq_zero_of_le (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N)
    (hxe : ∀ l m, m.degree = N → frobeniusRootCoeff p (d l) (f l) m = coeff m (additivityDefectPow κ N) * e l)
    (l : Fin r) (n : Fin 2 →₀ ℕ) (hn : N ≤ p ^ d l * n.degree) : coeff n (subLeadingCoboundary p d f e N l) = 0 := by
  have hpos : 0 < p ^ d l := pow_pos hp.out.pos _
  unfold subLeadingCoboundary
  rw [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul]
  rcases lt_or_eq_of_le hn with hlt | heqn
  · have h1 : coeff n (f l) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change (f l).totalDegree < n.degree
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hN l) hlt)
    have h2 : coeff n (additivityDefectPow κ (N / p ^ d l)) = 0 := by
      apply (isHomogeneous_additivityDefectPow _).coeff_eq_zero
      have := Nat.mul_div_le N (p ^ d l)
      intro h; rw [h] at hlt; exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
    rw [h1, h2, mul_zero, sub_zero]
  · have hm : (p ^ d l • n).degree = N := by rw [map_nsmul, smul_eq_mul, heqn]
    have hx := hxe l _ hm
    rw [frobeniusRootCoeff_smul] at hx
    rw [hx]
    by_cases he : e l = 0
    · rw [he]; ring
    · have hNd : N / p ^ d l = n.degree := by rw [heqn, Nat.mul_div_cancel_left _ hpos]
      have : coeff (p ^ d l • n) (additivityDefectPow κ N) = coeff n (additivityDefectPow κ n.degree) := by
        rw [heqn, show p ^ d l * n.degree = n.degree * p ^ d l from mul_comm _ _, ← additivityDefectPow_pow_prime_pow,
          ← frobeniusRootCoeff_pow, frobeniusRootCoeff_smul, coeff_additivityDefectPow_pow_prime_pow]
      rw [hNd, this]; ring

lemma prime_pow_mul_totalDegree_subLeadingCoboundary_le (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N)
    (hxe : ∀ l m, m.degree = N → frobeniusRootCoeff p (d l) (f l) m = coeff m (additivityDefectPow κ N) * e l) (l : Fin r) :
    p ^ d l * (subLeadingCoboundary p d f e N l).totalDegree ≤ N - 1 := by
  by_cases hg : subLeadingCoboundary p d f e N l = 0
  · rw [hg, totalDegree_zero, mul_zero]; exact Nat.zero_le _
  · obtain ⟨n, hn, hdeg⟩ := Desingularization.SemistableReduction.AdditivePolynomials.exists_degree_eq_totalDegree _ hg
    by_contra hc
    exact (mem_support_iff.1 hn) (coeff_subLeadingCoboundary_eq_zero_of_le d f e N hN hxe l n (by rw [hdeg]; omega))

variable (α : Fin r → ℕ → κ)

noncomputable def coboundaryCorrection (p : ℕ) : Polynomial κ :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1),
    Polynomial.C (α l i * e l ^ p ^ i) * Polynomial.X ^ (N / p ^ d l * p ^ i)

lemma additivePolyEval_subLeadingCoboundary (γ : Polynomial κ) (heq : additivePolyEval p d α f = additivityDefect γ) :
    additivePolyEval p d α (subLeadingCoboundary p d f e N) = additivityDefect (γ - coboundaryCorrection d e N α p) := by
  have hs : subLeadingCoboundary p d f e N = f - fun l => C (e l) * additivityDefectPow κ (N / p ^ d l) := rfl
  rw [hs, additivePolyEval_sub, heq, additivityDefect_sub]
  congr 1
  unfold additivePolyEval coboundaryCorrection
  rw [additivityDefect_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [additivityDefect_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [additivityDefect_C_mul_X_pow, mul_pow, additivityDefectPow_pow_prime_pow, algebraMap_eq, C_mul, C_pow]
  ring

end Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm
