import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.DerivationValuationBound
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

section
variable {k A K : Type*} [Field k] [Field A] [Field K] [Algebra k A] [Algebra k K] [Algebra A K]
  [IsScalarTower k A K]

theorem derivation_eq_zero_of_isAlgebraic_tower [CharZero A] [Algebra.IsAlgebraic A K] (δ : Derivation k K K)
    (h0 : ∀ c : A, δ (algebraMap A K c) = 0) (h : K) : δ h = 0 := by
  let δ' : Derivation A K K := Derivation.mk'
    { toFun := δ
      map_add' := fun x y => map_add δ x y
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def] }
    (fun a b => δ.leibniz a b)
  have h1 := δ'.map_aeval (minpoly A h) h
  rw [minpoly.aeval, map_zero] at h1
  have hint : IsIntegral A h := (Algebra.IsAlgebraic.isAlgebraic h).isIntegral
  have h2 : Polynomial.aeval h (Polynomial.derivative (minpoly A h)) ≠ 0 :=
    (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval A h)
  rcases smul_eq_zero.1 h1.symm with h3 | h3
  · exact absurd h3 h2
  · exact h3

variable {n : ℕ} {t : Fin n → K} {D : Fin n → Derivation k K K}

theorem derivation_prod_natCast (hd : ∀ i j : Fin n, D i (t j) = if i = j then t j else 0) (i : Fin n)
    (a : Fin n → ℕ) (s : Finset (Fin n)) :
    D i (∏ j ∈ s, t j ^ a j) = (if i ∈ s then (a i : K) else 0) * ∏ j ∈ s, t j ^ a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Derivation.leibniz, ih, Derivation.leibniz_pow, hd]
    by_cases hij : i = j
    · subst hij
      simp only [hj, if_false, if_true, Finset.mem_insert, true_or, smul_eq_mul, zero_mul, mul_zero,
        zero_add, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (a i) with h0 | h0
      · simp [h0]
      · have : t i ^ a i = t i ^ (a i - 1) * t i := by
          rw [← pow_succ]; congr 1; omega
        rw [this]; ring
    · have : (i ∈ insert j s) ↔ i ∈ s := by simp [hij]
      simp only [hij, if_false, this, smul_eq_mul, smul_zero, mul_zero, add_zero]
      ring

theorem algebraicIndependent_of_dualBasis [CharZero k] (hd : ∀ i j : Fin n, D i (t j) = if i = j then t j else 0)
    (ht : ∀ j, t j ≠ 0) : AlgebraicIndependent k t := by
  classical
  have hT : ∀ (i : Fin n) (e : Fin n →₀ ℕ), D i (∏ j, t j ^ e j) = (e i : K) * ∏ j, t j ^ e j := by
    intro i e
    simpa using derivation_prod_natCast hd i e Finset.univ
  have hT0 : ∀ e : Fin n →₀ ℕ, ∏ j, t j ^ e j ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (ht j)
  have key : ∀ (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → k),
      ∑ e ∈ s, c e • ∏ j, t j ^ e j = 0 → ∀ e ∈ s, c e = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro c _ e he; simp at he
    | insert e₀ s he₀ ih =>
      intro c hc
      rw [Finset.sum_insert he₀] at hc
      have h1 : ∀ e ∈ s, c e = 0 := by
        intro e he
        have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
        obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hne
        have h2 : ∑ e ∈ s, (c e * ((e i : k) - (e₀ i : k))) • ∏ j, t j ^ e j = 0 := by
          have h3 := congrArg (D i) hc
          rw [map_add, map_zero, map_sum, Derivation.map_smul, hT] at h3
          have h4 : (e₀ i : K) * (c e₀ • ∏ j, t j ^ e₀ j + ∑ e ∈ s, c e • ∏ j, t j ^ e j) = 0 := by
            rw [hc, mul_zero]
          have h5 : ∑ e ∈ s, (c e * ((e i : k) - (e₀ i : k))) • ∏ j, t j ^ e j =
              (c e₀ • ((e₀ i : K) * ∏ j, t j ^ e₀ j) + ∑ e ∈ s, D i (c e • ∏ j, t j ^ e j)) -
              (e₀ i : K) * (c e₀ • ∏ j, t j ^ e₀ j + ∑ e ∈ s, c e • ∏ j, t j ^ e j) := by
            rw [mul_add, Finset.mul_sum, mul_smul_comm, add_sub_add_left_eq_sub,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Derivation.map_smul, hT, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul,
              map_sub, map_natCast, map_natCast]
            ring
          rw [h5, h3, h4, sub_zero]
        have h6 := ih _ h2 e he
        rcases mul_eq_zero.1 h6 with h7 | h7
        · exact h7
        · exact absurd (Nat.cast_injective (sub_eq_zero.1 h7)) hi
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · rw [Finset.sum_eq_zero (fun e' he' => by rw [h1 e' he', zero_smul]), add_zero] at hc
        exact (smul_eq_zero.1 hc).resolve_right (hT0 e)
      · exact h1 e he
  rw [algebraicIndependent_iff]
  intro P hP
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hP
  have h8 := key P.support (fun e => P.coeff e) (by
    rw [← hP]; exact Finset.sum_congr rfl fun e _ => by rw [Algebra.smul_def])
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hne (MvPolynomial.support_eq_empty.1 h))
  exact (MvPolynomial.mem_support_iff.1 he) (h8 e he)

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
