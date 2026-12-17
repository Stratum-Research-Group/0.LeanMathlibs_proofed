import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.LinearAutomorphism
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

namespace AdditivePolynomialNormalForm

lemma isCoboundary_of_isCocycle {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {r : ℕ}
    (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (hA : IsAnisotropic p d α) :
    ∀ (N : ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (γ : Polynomial κ),
      (∀ l, p ^ d l * (f l).totalDegree ≤ N) → addOne p d α f = difference γ →
      (∀ l, constantCoeff (f l) = 0) →
      ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l, f l = difference (e l) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f γ hN heq h0
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · refine ⟨0, fun l => by simp, fun l => ?_⟩
    have ht : (f l).totalDegree = 0 := by
      have h1 := hN l
      rw [hN0] at h1
      exact (Nat.mul_eq_zero.1 (Nat.le_zero.1 h1)).resolve_left (pow_ne_zero _ hp.out.ne_zero)
    rw [totalDegree_eq_zero_iff_eq_C, ← constantCoeff_eq, h0 l, C_0] at ht
    rw [ht, Pi.zero_apply, difference_zero]
  · obtain ⟨e, hxe, hne⟩ := exists_exponent d α hA f γ h0 N hN heq
    have hE : ∀ l, e l ≠ 0 → p ^ d l * (N / p ^ d l) = N ∧ 1 ≤ N / p ^ d l := by
      intro l hl
      obtain ⟨m, hm, hx⟩ := hne l hl
      exact exponent_ne_zero d f h0 N l m hm hx
    obtain ⟨e', he'0, he'⟩ := ih (N - 1) (by omega) (linearAutomorphism p d f e N) (γ - representation d e N α p)
      (composite_natDegree_le d f e N hN hxe) (composite_eq d f e N α γ heq) (composite_C d f e N h0 hE)
    refine ⟨fun l => e' l + Polynomial.C (e l) * Polynomial.X ^ (N / p ^ d l), fun l => ?_,
      fun l => ?_⟩
    · rw [Polynomial.coeff_add, he'0, Polynomial.coeff_C_mul_X_pow, zero_add]
      split_ifs with h
      · by_contra hl
        have h2 := (hE l hl).2
        omega
      · rfl
    · rw [difference_add, difference_monomial, ← he' l, linearAutomorphism, sub_add_cancel]

end AdditivePolynomialNormalForm

theorem cocycle_vanishing_low_degree {p : ℕ} [Fact p.Prime] : lowerCocycle.{u} p := by
  intro κ _ _ r d α hA f γ heq h0
  exact isCoboundary_of_isCocycle d α hA _ f γ (fun l => Finset.le_sup (f := fun l => p ^ d l * (f l).totalDegree)
    (Finset.mem_univ l)) heq h0

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
