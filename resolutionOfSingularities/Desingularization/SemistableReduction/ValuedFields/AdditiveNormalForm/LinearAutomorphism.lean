import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.LinearCoefficientExponent
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AnisotropicPolynomial
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {r : ℕ}

noncomputable def linearAutomorphism (p : ℕ) (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (e : Fin r → κ)
    (N : ℕ) (l : Fin r) : MvPolynomial (Fin 2) κ :=
  f l - C (e l) * subgroup κ (N / p ^ d l)

variable (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (e : Fin r → κ) (N : ℕ)

lemma composite_C (h0 : ∀ l, constantCoeff (f l) = 0)
    (hE : ∀ l, e l ≠ 0 → p ^ d l * (N / p ^ d l) = N ∧ 1 ≤ N / p ^ d l) (l : Fin r) :
    constantCoeff (linearAutomorphism p d f e N l) = 0 := by
  unfold linearAutomorphism
  by_cases he : e l = 0
  · simp [he, h0 l]
  · rw [map_sub, map_mul, substHom_C _ (hE l he).2, h0 l, mul_zero, sub_zero]

lemma coeff_composite (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N)
    (hxe : ∀ l m, m.degree = N → coordinate p (d l) (f l) m = coeff m (subgroup κ N) * e l)
    (l : Fin r) (n : Fin 2 →₀ ℕ) (hn : N ≤ p ^ d l * n.degree) : coeff n (linearAutomorphism p d f e N l) = 0 := by
  have hpos : 0 < p ^ d l := pow_pos hp.out.pos _
  unfold linearAutomorphism
  rw [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul]
  rcases lt_or_eq_of_le hn with hlt | heqn
  · have h1 : coeff n (f l) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change (f l).totalDegree < n.degree
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hN l) hlt)
    have h2 : coeff n (subgroup κ (N / p ^ d l)) = 0 := by
      apply (substHom_map_mul _).coeff_eq_zero
      have := Nat.mul_div_le N (p ^ d l)
      intro h; rw [h] at hlt; exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
    rw [h1, h2, mul_zero, sub_zero]
  · have hm : (p ^ d l • n).degree = N := by rw [map_nsmul, smul_eq_mul, heqn]
    have hx := hxe l _ hm
    rw [linearCoeff_smul] at hx
    rw [hx]
    by_cases he : e l = 0
    · rw [he]; ring
    · have hNd : N / p ^ d l = n.degree := by rw [heqn, Nat.mul_div_cancel_left _ hpos]
      have : coeff (p ^ d l • n) (subgroup κ N) = coeff n (subgroup κ n.degree) := by
        rw [heqn, show p ^ d l * n.degree = n.degree * p ^ d l from mul_comm _ _, ← substHom_pow,
          ← linearCoeff_pow, linearCoeff_smul, substHom_frobenius]
      rw [hNd, this]; ring

lemma composite_natDegree_le (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N)
    (hxe : ∀ l m, m.degree = N → coordinate p (d l) (f l) m = coeff m (subgroup κ N) * e l) (l : Fin r) :
    p ^ d l * (linearAutomorphism p d f e N l).totalDegree ≤ N - 1 := by
  by_cases hg : linearAutomorphism p d f e N l = 0
  · rw [hg, totalDegree_zero, mul_zero]; exact Nat.zero_le _
  · obtain ⟨n, hn, hdeg⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.exists_degree_eq_totalDegree _ hg
    by_contra hc
    exact (mem_support_iff.1 hn) (coeff_composite d f e N hN hxe l n (by rw [hdeg]; omega))

variable (α : Fin r → ℕ → κ)

noncomputable def representation (p : ℕ) : Polynomial κ :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1),
    Polynomial.C (α l i * e l ^ p ^ i) * Polynomial.X ^ (N / p ^ d l * p ^ i)

lemma composite_eq (γ : Polynomial κ) (heq : addOne p d α f = difference γ) :
    addOne p d α (linearAutomorphism p d f e N) = difference (γ - representation d e N α p) := by
  have hs : linearAutomorphism p d f e N = f - fun l => C (e l) * subgroup κ (N / p ^ d l) := rfl
  rw [hs, reduction_sub, heq, difference_sub]
  congr 1
  unfold addOne representation
  rw [difference_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [difference_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [difference_monomial, mul_pow, substHom_pow, algebraMap_eq, C_mul, C_pow]
  ring

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm
