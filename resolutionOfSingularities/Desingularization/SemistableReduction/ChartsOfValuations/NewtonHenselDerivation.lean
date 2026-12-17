import Desingularization.SemistableReduction.ChartsOfValuations.NewtonHenselSchurComplement
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.Charts.IntegralPolynomials

section
variable {k : Type u} [Field k] {ι : Type}

noncomputable def toMvPolynomial (G : Polynomial (MvPolynomial ι k)) : MvPolynomial (Unit ⊕ ι) k :=
  G.eval₂ (rename Sum.inr : MvPolynomial ι k →ₐ[k] _).toRingHom (X (.inl ()))

theorem aeval_toMvPolynomial {A : Type*} [CommRing A] [Algebra k A] (s : Unit ⊕ ι → A)
    (G : Polynomial (MvPolynomial ι k)) :
    aeval s (toMvPolynomial G) = (G.map (aeval (s ∘ Sum.inr)).toRingHom).eval (s (.inl ())) := by
  rw [toMvPolynomial, Polynomial.eval_map]
  have := Polynomial.hom_eval₂ G (rename Sum.inr : MvPolynomial ι k →ₐ[k] _).toRingHom
    (aeval s).toRingHom (X (.inl ()))
  refine this.trans ?_
  congr 1
  · exact RingHom.ext fun p => by simp [aeval_rename]
  · simp

theorem pderiv_inl_rename_inr (p : MvPolynomial ι k) : pderiv (Sum.inl () : Unit ⊕ ι) (rename Sum.inr p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => simp [Derivation.leibniz, h, pderiv_X]

theorem pderiv_inl_toMvPolynomial (G : Polynomial (MvPolynomial ι k)) :
    pderiv (Sum.inl () : Unit ⊕ ι) (toMvPolynomial G) = toMvPolynomial (Polynomial.derivative G) := by
  classical
  induction G using Polynomial.induction_on with
  | C a => simp [toMvPolynomial]; exact pderiv_inl_rename_inr a
  | add p q hp hq => simp only [toMvPolynomial, Polynomial.eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | monomial n a h =>
    have hr : pderiv (Sum.inl () : Unit ⊕ ι) (rename Sum.inr a) = 0 := pderiv_inl_rename_inr a
    simp only [hr, toMvPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_inl_rename_inr, pderiv_X, smul_zero, add_zero,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_natCast, Polynomial.eval₂_X_pow]
    simp [hr, smul_eq_mul, nsmul_eq_mul]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem derivation_aeval_eq_of_aeval_eq_zero {K : IntermediateField k Ω} (D : Derivation k K Ω) (τK : Unit ⊕ ι → K)
    (Γ : MvPolynomial (Unit ⊕ ι) k) (hΓ : aeval τK Γ = 0) (γ : Ω)
    (hγ : ((aeval τK (pderiv (.inl ()) Γ) : K) : Ω) = γ) (hγ0 : γ ≠ 0) (j : ι) (ν : Ω)
    (hDt : ∀ j', D (τK (.inr j')) = if j = j' then ν else 0) (p : MvPolynomial (Unit ⊕ ι) k) :
    D (aeval τK p) = (((aeval τK (pderiv (.inr j) p) : K) : Ω) - ((aeval τK (pderiv (.inl ()) p) : K) : Ω) *
      (γ⁻¹ * ((aeval τK (pderiv (.inr j) Γ) : K) : Ω))) * ν := by
  classical
  have key : ∀ q : MvPolynomial (Unit ⊕ ι) k, D (aeval τK q) =
      ((aeval τK (pderiv (.inl ()) q) : K) : Ω) * D (τK (.inl ())) +
        ((aeval τK (pderiv (.inr j) q) : K) : Ω) * ν := by
    intro q
    rw [derivation_aeval_eq_sum_pderiv D τK q, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, hDt, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_ite, mul_zero]
  have h0 := key Γ
  rw [hΓ, map_zero, hγ] at h0
  rw [key p]
  have hφ : D (τK (.inl ())) = -(((aeval τK (pderiv (.inr j) Γ) : K) : Ω) * ν) / γ := by
    rw [eq_div_iff hγ0]; linear_combination -h0
  rw [hφ]; field_simp; ring

theorem derivation_prod_pow_eq {K : IntermediateField k Ω} (D : Derivation k K Ω) {r : ℕ} (x : Fin r → K) (a : Fin r → ℕ)
    (c : Fin r → Ω) (hD : ∀ l, D (x l) = c l * x l) :
    D (∏ l, x l ^ a l) = (∑ l, (a l : Ω) * c l) * ((∏ l, x l ^ a l : K) : Ω) := by
  classical
  have : ∀ s : Finset (Fin r), D (∏ l ∈ s, x l ^ a l) = (∑ l ∈ s, (a l : Ω) * c l) * ((∏ l ∈ s, x l ^ a l : K) : Ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, Derivation.leibniz, ih, Derivation.leibniz_pow, hD]
      simp only [nsmul_eq_mul]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, nsmul_eq_mul, IntermediateField.coe_mul,
        IntermediateField.coe_pow, IntermediateField.coe_prod]
      rcases Nat.eq_zero_or_pos (a b) with h | h
      · simp [h]
      · obtain ⟨m, hm⟩ : ∃ m, a b = m + 1 := ⟨a b - 1, by omega⟩
        rw [hm]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ, map_natCast]; ring
  exact this Finset.univ

end

section
variable {F : Type u} [Field F] (v : Valuation F ℝ≥0)

theorem eq_of_eval_eq_zero_of_valuation_sub_lt_one (f : Polynomial F) (hf : ∀ n, v (f.coeff n) ≤ 1) (y1 y2 : F) (h1 : v y1 ≤ 1)
    (h2 : v y2 ≤ 1) (h12 : v (y2 - y1) < 1) (hd : v ((Polynomial.derivative f).eval y1) = 1)
    (r1 : f.eval y1 = 0) (r2 : f.eval y2 = 0) : y1 = y2 := by
  obtain ⟨q, hq, e⟩ := Desingularization.SemistableReduction.Charts.NewtonLemma.exists_eval_eq_add_derivative_add_sq_mul_subring (S := v.integer) (P := f) hf (a := y2) (b := y1) h2 h1
  rw [r1, r2, zero_add] at e
  have e' : (y2 - y1) * ((Polynomial.derivative f).eval y1 + (y2 - y1) * q) = 0 := by
    linear_combination -e
  rcases mul_eq_zero.1 e' with h | h
  · exact (sub_eq_zero.1 h).symm
  · exfalso
    have hs : v ((y2 - y1) * q) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h12
    have : v ((Polynomial.derivative f).eval y1 + (y2 - y1) * q) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left v (by rw [hd]; exact hs), hd]
    rw [h, map_zero] at this; exact zero_ne_one this

theorem valuation_aeval_le_one {k : Type u} [Field k] [Algebra k F] (hv : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {σ : Type*} (T : σ → F) (hT : ∀ i, v (T i) ≤ 1) (p : MvPolynomial σ k) : v (aeval T p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]; by_cases ha : a = 0
    · simp [ha]
    · exact (hv a ha).le
  | add p q hp hq => rw [map_add]; exact Valuation.map_add_le v hp hq
  | mul_X p n h => rw [map_mul, aeval_X, map_mul]; exact mul_le_one' h (hT n)

end
end Desingularization.SemistableReduction.Charts.IntegralPolynomials
