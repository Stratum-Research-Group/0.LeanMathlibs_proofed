import Desingularization.SemistableReduction.AdditivePolynomials.UnitriangularPoints

open Polynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting

section
variable {κ : Type u} [Field κ] {p : ℕ}

theorem exists_eq_prime_pow_of_add_one_pow (hp : p.Prime) [CharP κ p] :
    ∀ k : ℕ, ((X + 1 : κ[X]) ^ k = X ^ k + 1) → ∃ j, k = p ^ j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h2 : (1 : κ[X]) = 1 + 1 := by simpa using hk
    have : (1 : κ[X]) = 0 := by
      have := congrArg (fun q => q - 1) h2; simpa using this
    exact one_ne_zero this
  have hc := congrArg (fun q => q.coeff 1) hk
  simp only [coeff_X_add_one_pow, Nat.choose_one_right, coeff_add, coeff_X_pow, coeff_one] at hc
  by_cases h1 : k = 1
  · exact ⟨0, by simp [h1]⟩
  have hk1 : (k : κ) = 0 := by
    rw [hc]; simp [Ne.symm h1]
  rw [CharP.cast_eq_zero_iff κ p] at hk1
  obtain ⟨k', rfl⟩ := hk1
  have hp1 := hp.one_lt
  have hk'0 : k' ≠ 0 := by rintro rfl; simp at hk0
  have hlt : k' < p * k' := by
    have : 1 * k' < p * k' := Nat.mul_lt_mul_of_pos_right hp1 (Nat.pos_of_ne_zero hk'0)
    simpa using this
  haveI : Fact p.Prime := ⟨hp⟩
  have e1 : (X + 1 : κ[X]) ^ (p * k') = expand κ p ((X + 1) ^ k') := by
    rw [pow_mul, add_pow_char, one_pow, map_pow, map_add, expand_X, map_one]
  have e2 : (X ^ (p * k') + 1 : κ[X]) = expand κ p (X ^ k' + 1) := by
    rw [map_add, map_pow, expand_X, map_one, ← pow_mul]
  rw [e1, e2] at hk
  obtain ⟨j, hj⟩ := ih k' hlt ((expand_injective hp.pos) hk)
  exact ⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩

theorem coeff_aeval_C_mul_X (γ : κ[X]) (a : κ[X]) (k : ℕ) :
    (aeval (C a * X : κ[X][X]) γ).coeff k = C (γ.coeff k) * a ^ k := by
  rw [aeval_def, eval₂_eq_sum_range, finsetSum_coeff]
  have : ∀ i, (algebraMap κ κ[X][X] (γ.coeff i) * (C a * X) ^ i) =
      C (C (γ.coeff i) * a ^ i) * X ^ i := fun i => by
    rw [mul_pow, ← C_pow, ← mul_assoc, C_mul]; rfl
  simp only [this, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

end

section
variable {κ : Type u} [Field κ] {p : ℕ}

theorem exists_eq_prime_pow_of_coeff_ne_zero (hp : p.Prime) [CharP κ p] (γ : κ[X])
    (h : aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) κ) γ =
      aeval (MvPolynomial.X 0) γ + aeval (MvPolynomial.X 1) γ) (k : ℕ) (hk : γ.coeff k ≠ 0) :
    ∃ j, k = p ^ j := by
  let φ : MvPolynomial (Fin 2) κ →ₐ[κ] κ[X][X] := MvPolynomial.aeval ![C X * X, X]
  have h2 := congrArg φ h
  rw [map_add, ← aeval_algHom_apply, ← aeval_algHom_apply, ← aeval_algHom_apply] at h2
  have e0 : φ (MvPolynomial.X 0 + MvPolynomial.X 1) = C (X + 1) * X := by
    simp only [φ, map_add, MvPolynomial.aeval_X]
    simp [C_add, add_mul]
  have e1 : φ (MvPolynomial.X 0) = C X * X := by simp [φ]
  have e2 : φ (MvPolynomial.X 1) = C 1 * X := by simp [φ]
  rw [e0, e1, e2] at h2
  have h3 := congrArg (fun q => q.coeff k) h2
  simp only [coeff_add, coeff_aeval_C_mul_X, one_pow, mul_one] at h3
  rw [show C (γ.coeff k) * X ^ k + C (γ.coeff k) = C (γ.coeff k) * (X ^ k + 1) by ring] at h3
  exact exists_eq_prime_pow_of_add_one_pow hp k (mul_left_cancel₀ (C_ne_zero.mpr hk) h3)

theorem aeval_eq_sum_coeff_prime_pow_of_additive (hp : p.Prime) [CharP κ p] (γ : κ[X])
    (h : aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) κ) γ =
      aeval (MvPolynomial.X 0) γ + aeval (MvPolynomial.X 1) γ)
    {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    aeval t γ = ∑ i ∈ Finset.range (γ.natDegree + 1), algebraMap κ R (γ.coeff (p ^ i)) * t ^ p ^ i := by
  classical
  have hinj : Function.Injective fun i : ℕ => p ^ i := Nat.pow_right_injective hp.two_le
  rw [aeval_eq_sum_range]
  rw [← Finset.sum_image (f := fun k => algebraMap κ R (γ.coeff k) * t ^ k)
    (fun a _ b _ hab => hinj hab)]
  simp only [← Algebra.smul_def]
  rw [← Finset.sum_filter_of_ne (p := fun k => γ.coeff k ≠ 0)
      (fun k _ hk => by intro h0; apply hk; rw [h0, zero_smul]),
    ← Finset.sum_filter_of_ne (s := Finset.image (fun i => p ^ i) (Finset.range (γ.natDegree + 1)))
      (p := fun k => γ.coeff k ≠ 0) (fun k _ hk => by intro h0; apply hk; rw [h0, zero_smul])]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hk1, hk2⟩
    obtain ⟨j, rfl⟩ := exists_eq_prime_pow_of_coeff_ne_zero hp γ h k hk2
    exact ⟨⟨j, by have := Nat.lt_pow_self hp.one_lt (n := j); omega, rfl⟩, hk2⟩
  · rintro ⟨⟨j, _, rfl⟩, hk2⟩
    exact ⟨Nat.lt_succ_of_le (le_natDegree_of_ne_zero hk2), hk2⟩

end

end Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting
