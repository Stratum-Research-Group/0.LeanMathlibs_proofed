import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalPBasis.PowAdditivityDefect
import Desingularization.LogResolution.OrthonormalPBasis.AnisotropicKernel
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {r : ℕ}

noncomputable def subLeadingAdditivityDefect (p : ℕ) (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (e : Fin r → κ)
    (N : ℕ) (l : Fin r) : MvPolynomial (Fin 2) κ :=
  f l - C (e l) * powAdditivityDefect κ (N / p ^ d l)

variable (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (e : Fin r → κ) (N : ℕ)

lemma constantCoeff_subLeadingAdditivityDefect (h0 : ∀ l, constantCoeff (f l) = 0)
    (hE : ∀ l, e l ≠ 0 → p ^ d l * (N / p ^ d l) = N ∧ 1 ≤ N / p ^ d l) (l : Fin r) :
    constantCoeff (subLeadingAdditivityDefect p d f e N l) = 0 := by
  unfold subLeadingAdditivityDefect
  by_cases he : e l = 0
  · simp [he, h0 l]
  · rw [map_sub, map_mul, constantCoeff_powAdditivityDefect _ (hE l he).2, h0 l, mul_zero, sub_zero]

lemma coeff_subLeadingAdditivityDefect_eq_zero (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N)
    (hxe : ∀ l m, m.degree = N → coeffPowRoot p (d l) (f l) m = coeff m (powAdditivityDefect κ N) * e l)
    (l : Fin r) (n : Fin 2 →₀ ℕ) (hn : N ≤ p ^ d l * n.degree) : coeff n (subLeadingAdditivityDefect p d f e N l) = 0 := by
  have hpos : 0 < p ^ d l := pow_pos hp.out.pos _
  unfold subLeadingAdditivityDefect
  rw [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul]
  rcases lt_or_eq_of_le hn with hlt | heqn
  · have h1 : coeff n (f l) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change (f l).totalDegree < n.degree
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hN l) hlt)
    have h2 : coeff n (powAdditivityDefect κ (N / p ^ d l)) = 0 := by
      apply (isHomogeneous_powAdditivityDefect _).coeff_eq_zero
      have := Nat.mul_div_le N (p ^ d l)
      intro h; rw [h] at hlt; exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
    rw [h1, h2, mul_zero, sub_zero]
  · have hm : (p ^ d l • n).degree = N := by rw [map_nsmul, smul_eq_mul, heqn]
    have hx := hxe l _ hm
    rw [coeffPowRoot_prime_pow_smul] at hx
    rw [hx]
    by_cases he : e l = 0
    · rw [he]; ring
    · have hNd : N / p ^ d l = n.degree := by rw [heqn, Nat.mul_div_cancel_left _ hpos]
      have : coeff (p ^ d l • n) (powAdditivityDefect κ N) = coeff n (powAdditivityDefect κ n.degree) := by
        rw [heqn, show p ^ d l * n.degree = n.degree * p ^ d l from mul_comm _ _, ← powAdditivityDefect_pow_prime_pow,
          ← coeffPowRoot_pow, coeffPowRoot_prime_pow_smul, coeff_powAdditivityDefect_pow_prime_pow]
      rw [hNd, this]; ring

lemma totalDegree_subLeadingAdditivityDefect_le (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N)
    (hxe : ∀ l m, m.degree = N → coeffPowRoot p (d l) (f l) m = coeff m (powAdditivityDefect κ N) * e l) (l : Fin r) :
    p ^ d l * (subLeadingAdditivityDefect p d f e N l).totalDegree ≤ N - 1 := by
  by_cases hg : subLeadingAdditivityDefect p d f e N l = 0
  · rw [hg, totalDegree_zero, mul_zero]; exact Nat.zero_le _
  · obtain ⟨n, hn, hdeg⟩ := Desingularization.LogResolution.AdditivePolynomials.exists_mem_support_degree_eq_totalDegree _ hg
    by_contra hc
    exact (mem_support_iff.1 hn) (coeff_subLeadingAdditivityDefect_eq_zero d f e N hN hxe l n (by rw [hdeg]; omega))

variable (α : Fin r → ℕ → κ)

noncomputable def additiveCorrection (p : ℕ) : Polynomial κ :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1),
    Polynomial.C (α l i * e l ^ p ^ i) * Polynomial.X ^ (N / p ^ d l * p ^ i)

lemma evalAdditivePolynomial_subLeadingAdditivityDefect (γ : Polynomial κ) (heq : evalAdditivePolynomial p d α f = additivityDefect γ) :
    evalAdditivePolynomial p d α (subLeadingAdditivityDefect p d f e N) = additivityDefect (γ - additiveCorrection d e N α p) := by
  have hs : subLeadingAdditivityDefect p d f e N = f - fun l => C (e l) * powAdditivityDefect κ (N / p ^ d l) := rfl
  rw [hs, evalAdditivePolynomial_sub, heq, additivityDefect_sub]
  congr 1
  unfold evalAdditivePolynomial additiveCorrection
  rw [additivityDefect_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [additivityDefect_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [additivityDefect_C_mul_X_pow, mul_pow, powAdditivityDefect_pow_prime_pow, algebraMap_eq, C_mul, C_pow]
  ring

end Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm
