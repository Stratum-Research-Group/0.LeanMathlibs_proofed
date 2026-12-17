import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.CommutativeAlgebra.ProdOneAddXZPow
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
universe u v

section
variable {R : Type v} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ] (P : σ → Prop) [DecidablePred P]

noncomputable def zeroVars (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun N => if (∀ i, P i → N i = 0) then coeff N F else 0

theorem coeff_zeroVars (F : MvPowerSeries σ R) (N : σ →₀ ℕ) :
    coeff N (zeroVars P F) = if (∀ i, P i → N i = 0) then coeff N F else 0 := rfl

noncomputable def zeroVarsRingHom : MvPowerSeries σ R →+* MvPowerSeries σ R where
  toFun := zeroVars P
  map_one' := by
    ext N
    rw [coeff_zeroVars, coeff_one]
    by_cases h : N = 0
    · subst h; simp
    · simp [h]
  map_mul' F G := by
    ext N
    rw [coeff_zeroVars, coeff_mul, coeff_mul]
    split_ifs with h
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have h1 : ∀ i, P i → q.1 i = 0 := fun i hi => by
        have := h i hi; rw [← hq, Finsupp.add_apply] at this; omega
      have h2 : ∀ i, P i → q.2 i = 0 := fun i hi => by
        have := h i hi; rw [← hq, Finsupp.add_apply] at this; omega
      rw [coeff_zeroVars, coeff_zeroVars, if_pos h1, if_pos h2]
    · symm
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [coeff_zeroVars, coeff_zeroVars]
      by_cases h1 : ∀ i, P i → q.1 i = 0
      · have h2 : ¬ ∀ i, P i → q.2 i = 0 := by
          intro h2; apply h; intro i hi; rw [← hq, Finsupp.add_apply, h1 i hi, h2 i hi]
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  map_zero' := by
    ext N; rw [coeff_zeroVars]; simp
  map_add' F G := by
    ext N
    rw [coeff_zeroVars, map_add, map_add, coeff_zeroVars, coeff_zeroVars]
    split_ifs <;> simp

theorem coeff_zeroVarsRingHom (F : MvPowerSeries σ R) (N : σ →₀ ℕ) :
    coeff N (zeroVarsRingHom P F) = if (∀ i, P i → N i = 0) then coeff N F else 0 := rfl

theorem zeroVarsRingHom_C (a : R) : zeroVarsRingHom P (C a : MvPowerSeries σ R) = C a := by
  ext N
  rw [coeff_zeroVarsRingHom, coeff_C]
  by_cases h : N = 0
  · subst h; simp
  · simp [h]

theorem zeroVarsRingHom_X (i : σ) : zeroVarsRingHom P (X i : MvPowerSeries σ R) = if P i then 0 else X i := by
  ext N
  rw [coeff_zeroVarsRingHom, coeff_X]
  by_cases hi : P i
  · rw [if_pos hi, map_zero]
    by_cases hN : N = Finsupp.single i 1
    · rw [if_neg]
      intro h; have := h i hi; rw [hN, Finsupp.single_eq_same] at this; exact one_ne_zero this
    · simp [hN]
  · rw [if_neg hi, coeff_X]
    by_cases hN : N = Finsupp.single i 1
    · have hc : ∀ j, P j → N j = 0 := by
        intro j hj; rw [hN, Finsupp.single_apply, if_neg]; rintro rfl; exact hi hj
      rw [if_pos hc]
    · simp only [if_neg hN, ite_self]

end

section
variable {k : Type u} [Field k] {σ : Type} [Fintype σ] [DecidableEq σ]

section
variable (P : σ → Prop) [DecidablePred P]
theorem map_zeroVarsRingHom_oneAddXUnit_of_not {i : σ} (hi : ¬ P i) : Units.map (zeroVarsRingHom P : MvPowerSeries σ k →+* MvPowerSeries σ k).toMonoidHom (oneAddXUnit i) = oneAddXUnit i := by
  apply Units.ext
  rw [Units.coe_map, coe_oneAddXUnit]
  show zeroVarsRingHom P (1 + X i) = 1 + X i
  rw [map_add, map_one, zeroVarsRingHom_X, if_neg hi]

theorem zeroVarsRingHom_prodOneAddXZPow_of_forall_eq_zero (p : σ → ℤ) (hp : ∀ i, P i → p i = 0) :
    zeroVarsRingHom P ((prodOneAddXZPow p : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k) = ((prodOneAddXZPow p : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k) := by
  have : Units.map (zeroVarsRingHom P : MvPowerSeries σ k →+* MvPowerSeries σ k).toMonoidHom (prodOneAddXZPow p) = prodOneAddXZPow p := by
    rw [prodOneAddXZPow, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow]
    by_cases hi : P i
    · rw [hp i hi, zpow_zero, zpow_zero]
    · rw [map_zeroVarsRingHom_oneAddXUnit_of_not P hi]
  have h2 := congrArg Units.val this
  rw [Units.coe_map] at h2
  exact h2

theorem constantCoeff_prodOneAddXZPow (p : σ → ℤ) :
    constantCoeff ((prodOneAddXZPow p : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k) = 1 := by
  have : Units.map (constantCoeff : MvPowerSeries σ k →+* k).toMonoidHom (prodOneAddXZPow p) = 1 := by
    rw [prodOneAddXZPow, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_zpow]
    have : Units.map (constantCoeff : MvPowerSeries σ k →+* k).toMonoidHom (oneAddXUnit i) = 1 := by
      apply Units.ext
      rw [Units.coe_map, coe_oneAddXUnit]
      show constantCoeff (1 + X i : MvPowerSeries σ k) = 1
      simp
    rw [this, one_zpow]
  have h2 := congrArg Units.val this
  rw [Units.coe_map] at h2
  exact h2

end

theorem coeff_prodOneAddXZPow_eq_zero (p : σ → ℤ) (j : σ) (hpj : p j = 0) (N : σ →₀ ℕ) (hN : N j ≠ 0) :
    coeff N ((prodOneAddXZPow p : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k) = 0 := by
  rw [← zeroVarsRingHom_prodOneAddXZPow_of_forall_eq_zero (fun i => i = j) p (fun i hi => hi ▸ hpj), coeff_zeroVarsRingHom, if_neg]
  intro h; exact hN (h j rfl)

theorem coeff_prod_one_add_X_pow (n : σ → ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm n) (∏ i, (1 + MvPolynomial.X i) ^ n i : MvPolynomial σ k) = 1 := by
  classical
  have h1 : ∀ i, ((1 + MvPolynomial.X i) ^ n i : MvPolynomial σ k) =
      ∑ m ∈ Finset.range (n i + 1), MvPolynomial.C ((n i).choose m : k) * MvPolynomial.X i ^ m := by
    intro i
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_comm, map_natCast]
  simp only [h1]
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (fun i => n i)]
  · have : (∏ i, MvPolynomial.C ((n i).choose (n i) : k) * MvPolynomial.X i ^ n i : MvPolynomial σ k) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm n) 1 := by
      simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul]
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      · simp
      · intro i; simp
    rw [this, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro x _ hx
    have : (∏ i, MvPolynomial.C ((n i).choose (x i) : k) * MvPolynomial.X i ^ x i : MvPolynomial σ k) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm x) (∏ i, ((n i).choose (x i) : k)) := by
      rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      · simp
      · intro i; simp
    rw [this, MvPolynomial.coeff_monomial, if_neg]
    intro h
    apply hx
    funext i
    have := congrArg (fun f : σ →₀ ℕ => f i) h
    simpa using this
  · intro h; exfalso; apply h
    rw [Fintype.mem_piFinset]
    intro i; simp

theorem coeff_prodOneAddXZPow_yPart_eq_one (isY : σ → Bool) (p : σ → ℤ) (hp : ∀ i, isY i = true → 0 ≤ p i) :
    coeff (Finsupp.equivFunOnFinite.symm (fun i => if isY i then (p i).toNat else 0))
      ((prodOneAddXZPow p : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k) = 1 := by
  classical
  set n : σ → ℕ := fun i => if isY i then (p i).toNat else 0 with hn
  set N := Finsupp.equivFunOnFinite.symm n with hN
  set p1 : σ → ℤ := fun i => (n i : ℤ) with hp1
  set p2 : σ → ℤ := p - p1 with hp2
  have hsplit : p = p1 + p2 := by rw [hp2]; abel
  have hp2Y : ∀ i, isY i = true → p2 i = 0 := by
    intro i hi
    simp only [hp2, hp1, hn, Pi.sub_apply, hi, if_true]
    rw [Int.toNat_of_nonneg (hp i hi)]; ring
  rw [hsplit, prodOneAddXZPow_add, Units.val_mul, hp1, coe_prodOneAddXZPow_natCast, coeff_mul]
  rw [Finset.sum_eq_single (N, 0)]
  · rw [MvPolynomial.coeff_coe, coeff_prod_one_add_X_pow, one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_prodOneAddXZPow]
  · intro q hq hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hq2 : q.2 ≠ 0 := by
      intro h0; apply hne; ext1
      · rw [← hq, h0, add_zero]
      · exact h0
    obtain ⟨i, hi⟩ : ∃ i, q.2 i ≠ 0 := by
      by_contra h; push_neg at h; exact hq2 (Finsupp.ext h)
    have hNi : N i ≠ 0 := by
      intro h0; have := congrArg (fun f : σ →₀ ℕ => f i) hq; simp only [Finsupp.add_apply] at this; omega
    have hYi : isY i = true := by
      by_contra h; apply hNi; simp [hN, hn, h]
    rw [← zeroVarsRingHom_prodOneAddXZPow_of_forall_eq_zero (fun i => isY i = true) p2 hp2Y, coeff_zeroVarsRingHom, if_neg, mul_zero]
    intro h; exact hi (h i hYi)
  · intro h; exfalso; exact h (by simp)

end

section
variable {k : Type u} [Field k] {B : Type v} [CommRing B] [Algebra k B] {ι : Type} [DecidableEq ι]

theorem exists_aeval_update_eq_add_pderiv_add_sq_mul (q : MvPolynomial ι k) (x : ι → B) (i0 : ι) (h : B) :
    ∃ s : B, MvPolynomial.aeval (Function.update x i0 (x i0 + h)) q =
      MvPolynomial.aeval x q + h * MvPolynomial.aeval x (MvPolynomial.pderiv i0 q) + h ^ 2 * s := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨s1, h1⟩ := hp
    obtain ⟨s2, h2⟩ := hq
    exact ⟨s1 + s2, by rw [map_add, map_add, map_add, map_add, h1, h2]; ring⟩
  | mul_X p j hp =>
    obtain ⟨s, hs⟩ := hp
    rw [map_mul, hs, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul]
    simp only [MvPolynomial.aeval_X]
    by_cases hj : j = i0
    · subst hj
      rw [Function.update_self, MvPolynomial.pderiv_X_self, map_one]
      exact ⟨MvPolynomial.aeval x (MvPolynomial.pderiv j p) + s * x j + s * h, by ring⟩
    · rw [Function.update_of_ne hj, MvPolynomial.pderiv_X_of_ne hj, map_zero]
      exact ⟨s * x j, by ring⟩

end
end Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
