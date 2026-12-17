import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.DifferenceOperator
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {r : ℕ}

lemma linearCoeff_ne_zero {σ : Type} (k : ℕ) (g : MvPolynomial σ κ) (m : σ →₀ ℕ) (h : coordinate p k g m ≠ 0) :
    ∃ n, m = p ^ k • n ∧ coeff n g ≠ 0 := by
  unfold coordinate at h
  split_ifs at h with hd
  · exact ⟨degree (p ^ k) m, (smul_normalized _ m hd).symm, h⟩
  · exact absurd rfl h

lemma exists_exponent (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (hA : IsAnisotropic p d α)
    (f : Fin r → MvPolynomial (Fin 2) κ) (γ : Polynomial κ) (h0 : ∀ l, constantCoeff (f l) = 0)
    (N : ℕ) (hN : ∀ l, p ^ d l * (f l).totalDegree ≤ N) (heq : addOne p d α f = difference γ) :
    ∃ e : Fin r → κ, (∀ l m, m.degree = N → coordinate p (d l) (f l) m = coeff m (subgroup κ N) * e l) ∧
      ∀ l, e l ≠ 0 → ∃ m, m.degree = N ∧ coordinate p (d l) (f l) m ≠ 0 := by
  have key : ∀ m : Fin 2 →₀ ℕ, m.degree = N →
      ∑ l, α l (d l) * coordinate p (d l) (f l) m ^ p ^ d l = γ.coeff N * coeff m (subgroup κ N) := by
    intro m hm
    rw [← leadingCoeff_reduction d α f h0 N hN m hm.ge, heq, coeff_difference γ N m hm]
  by_cases hb : ∃ m₁ : Fin 2 →₀ ℕ, m₁.degree = N ∧ coeff m₁ (subgroup κ N) ≠ 0
  · obtain ⟨m₁, hm₁, hb1⟩ := hb
    set b₁ := coeff m₁ (subgroup κ N) with hb₁
    have hse : ∑ l, α l (d l) * (coordinate p (d l) (f l) m₁ / b₁) ^ p ^ d l = γ.coeff N := by
      simp_rw [div_pow, hb₁, substHom_frobenius, ← mul_div_assoc]
      rw [← Finset.sum_div, key m₁ hm₁, mul_div_cancel_right₀ _ hb1]
    refine ⟨fun l => coordinate p (d l) (f l) m₁ / b₁, ?_, ?_⟩
    · intro l m hm
      have hA' := hA (fun l => coordinate p (d l) (f l) m - coeff m (subgroup κ N) * (coordinate p (d l) (f l) m₁ / b₁)) (by
        simp_rw [sub_pow_char_pow, mul_pow, substHom_frobenius, mul_sub]
        rw [Finset.sum_sub_distrib, key m hm]
        have : ∑ l, α l (d l) * (coeff m (subgroup κ N) * (coordinate p (d l) (f l) m₁ / b₁) ^ p ^ d l) =
            coeff m (subgroup κ N) * ∑ l, α l (d l) * (coordinate p (d l) (f l) m₁ / b₁) ^ p ^ d l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [this, hse]; ring)
      exact sub_eq_zero.1 (congrFun hA' l)
    · intro l hl
      refine ⟨m₁, hm₁, fun h => hl ?_⟩
      simp [h]
  · push Not at hb
    refine ⟨0, fun l m hm => ?_, fun l hl => absurd rfl hl⟩
    rw [Pi.zero_apply, mul_zero]
    have := hA _ ((key m hm).trans (by rw [hb m hm, mul_zero]))
    exact congrFun this l

lemma exponent_ne_zero (d : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (h0 : ∀ l, constantCoeff (f l) = 0)
    (N : ℕ) (l : Fin r) (m : Fin 2 →₀ ℕ) (hm : m.degree = N) (hx : coordinate p (d l) (f l) m ≠ 0) :
    p ^ d l * (N / p ^ d l) = N ∧ 1 ≤ N / p ^ d l := by
  obtain ⟨n, rfl, hn⟩ := linearCoeff_ne_zero (d l) (f l) m hx
  have hpos : 0 < p ^ d l := pow_pos hp.out.pos _
  rw [map_nsmul, smul_eq_mul] at hm
  subst hm
  rw [Nat.mul_div_cancel_left _ hpos]
  refine ⟨rfl, Nat.one_le_iff_ne_zero.2 fun h => hn ?_⟩
  rw [(Finsupp.degree_eq_zero_iff n).1 h, ← constantCoeff_eq, h0 l]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm
