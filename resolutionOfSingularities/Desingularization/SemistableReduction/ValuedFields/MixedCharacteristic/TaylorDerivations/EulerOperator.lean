import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open MvPolynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {n : ℕ} {τ : Fin n → L}
  {d : Fin n → Derivation k L L}

theorem derivation_aeval (hd : ∀ i j, d i (τ j) = if i = j then τ j else 0) (i : Fin n)
    (P : MvPolynomial (Fin n) k) : d i (aeval τ P) = aeval τ (X i * pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, hd, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, pderiv_X_self]
      simp only [map_mul, map_add, aeval_X, map_one]; ring
    · rw [if_neg hij, pderiv_X_of_ne (Ne.symm hij)]
      simp only [map_mul, map_add, aeval_X, map_zero]; ring

theorem coeff_eulerOperator (i : Fin n) (P : MvPolynomial (Fin n) k) (a : Fin n →₀ ℕ) :
    coeff a (X i * pderiv i P) = (a i : k) * coeff a P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [X_mul_pderiv_monomial, AddMonoidAlgebra.coeff_smul_apply, coeff_monomial]
    split_ifs with h
    · rw [h, nsmul_eq_mul]
    · simp
  | add p q hp hq => simp only [map_add, mul_add, MvPolynomial.coeff_add_apply, hp, hq]

theorem algebraicIndependent_of_dual [CharZero k]
    (hd : ∀ i j, d i (τ j) = if i = j then τ j else 0) (h0 : ∀ j, τ j ≠ 0) :
    AlgebraicIndependent k τ := by
  rw [algebraicIndependent_iff]
  intro P
  induction hN : P.support.card using Nat.strong_induction_on generalizing P with
  | _ N ih =>
    intro hP
    by_contra hne
    obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hne (support_eq_empty.1 h))
    have hco : ∀ i a, coeff a (C (a0 i : k) * P - X i * pderiv i P) =
        ((a0 i : k) - (a i : k)) * coeff a P := fun i a => by
      rw [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, coeff_eulerOperator]; ring
    have hQ : ∀ i, C (a0 i : k) * P - X i * pderiv i P = 0 := fun i => by
      refine ih _ ?_ _ rfl ?_
      · rw [← hN]
        refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
        · rw [mem_support_iff, hco] at ha
          exact mem_support_iff.2 (right_ne_zero_of_mul ha)
        · have := hsub ha0
          rw [mem_support_iff, hco, sub_self, zero_mul] at this
          exact this rfl
      · rw [map_sub, map_mul, hP, mul_zero, ← derivation_aeval hd, hP, map_zero, sub_zero]
    have hsupp : ∀ a, coeff a P ≠ 0 → a = a0 := fun a ha => by
      ext i
      have := hco i a
      rw [hQ i, MvPolynomial.coeff_zero_apply] at this
      have h2 := (mul_eq_zero.1 this.symm).resolve_right ha
      exact (Nat.cast_injective (sub_eq_zero.1 h2)).symm
    have hmon : P = monomial a0 (coeff a0 P) := by
      ext a
      rw [coeff_monomial]
      split_ifs with h
      · rw [h]
      · by_contra h'
        exact h (hsupp a h').symm
    rw [hmon, aeval_monomial] at hP
    rcases mul_eq_zero.1 hP with h1 | h1
    · exact (mem_support_iff.1 ha0) ((algebraMap k L).injective (h1.trans (map_zero _).symm))
    · rw [Finsupp.prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨j, _, hj⟩ := h1
      exact h0 j ((pow_eq_zero_iff (n := a0 j) (fun h => by simp [h] at hj)).1 hj)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
