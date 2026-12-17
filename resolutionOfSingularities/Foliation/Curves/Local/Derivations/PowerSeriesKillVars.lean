import Mathlib

open MvPowerSeries

namespace Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal

section Kill
variable {σ R : Type*} [CommRing R]

open Classical in

noncomputable def killVarsFun (T : Set σ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun m => if ∀ i ∈ T, m i = 0 then coeff m f else 0

open Classical in
theorem coeff_killVarsFun (T : Set σ) (f : MvPowerSeries σ R) (m : σ →₀ ℕ) :
    coeff m (killVarsFun T f) = if ∀ i ∈ T, m i = 0 then coeff m f else 0 := rfl

noncomputable def killVars (T : Set σ) : MvPowerSeries σ R →+* MvPowerSeries σ R where
  toFun f := killVarsFun T f
  map_one' := by
    classical
    ext m
    rw [coeff_killVarsFun]
    split_ifs with h1
    · rfl
    · rw [coeff_one, if_neg]; rintro rfl; exact h1 fun i _ => rfl
  map_mul' := by
    classical
    intro f g
    ext m
    rw [coeff_killVarsFun, coeff_mul, coeff_mul]
    split_ifs with h
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : ∀ i ∈ T, p.1 i = 0 := fun i hi => by
        have := h i hi; rw [← hp, Finsupp.add_apply] at this; omega
      have h2 : ∀ i ∈ T, p.2 i = 0 := fun i hi => by
        have := h i hi; rw [← hp, Finsupp.add_apply] at this; omega
      rw [coeff_killVarsFun, coeff_killVarsFun, if_pos h1, if_pos h2]
    · refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_killVarsFun, coeff_killVarsFun]
      split_ifs with h1 h2
      · exfalso; apply h; intro i hi; rw [← hp, Finsupp.add_apply, h1 i hi, h2 i hi]
      · rw [MulZeroClass.mul_zero]
      · rw [MulZeroClass.zero_mul]
      · rw [MulZeroClass.zero_mul]
  map_zero' := by
    classical
    ext m
    rw [coeff_killVarsFun, map_zero]; split_ifs <;> rfl
  map_add' := by
    classical
    intro f g
    ext m
    rw [map_add, coeff_killVarsFun, coeff_killVarsFun, coeff_killVarsFun, map_add]; split_ifs <;> simp

open Classical in
theorem coeff_killVars (T : Set σ) (f : MvPowerSeries σ R) (m : σ →₀ ℕ) :
    coeff m (killVars T f) = if ∀ i ∈ T, m i = 0 then coeff m f else 0 := rfl

theorem ker_killVars_mono {T T' : Set σ} (h : T ⊆ T') :
    RingHom.ker (killVars (R := R) T) ≤ RingHom.ker (killVars (R := R) T') := by
  classical
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  ext m
  rw [coeff_killVars, map_zero]
  split_ifs with hm
  · have := congrArg (coeff m) hf
    rw [coeff_killVars, if_pos (fun i hi => hm i (h hi)), map_zero] at this
    exact this
  · rfl

theorem killVars_X_of_mem [Nontrivial R] {T : Set σ} {i : σ} (hi : i ∈ T) :
    killVars (R := R) T (X i) = 0 := by
  classical
  ext m
  rw [coeff_killVars, map_zero, coeff_X]
  split_ifs with h1 h2 <;> try rfl
  exfalso; have := h1 i hi; rw [h2, Finsupp.single_eq_same] at this; exact one_ne_zero this

theorem killVars_X_ne_zero_of_not_mem [Nontrivial R] {T : Set σ} {i : σ} (hi : i ∉ T) :
    killVars (R := R) T (X i) ≠ 0 := by
  classical
  intro h
  have := congrArg (coeff (Finsupp.single i 1)) h
  rw [coeff_killVars, if_pos, coeff_X, if_pos rfl, map_zero] at this
  · exact one_ne_zero this
  · intro j hj
    rw [Finsupp.single_apply, if_neg]
    rintro rfl; exact hi hj

end Kill

theorem le_ringKrullDim_of_map_eq_X {κ : Type*} [Field κ] {n : ℕ} {H : Type*} [CommRing H]
    (ψ : H →+* MvPowerSeries (Fin n) κ) (x : Fin n → H) (hx : ∀ i, ψ (x i) = X i) :
    ((n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim H := by
  have : IsDomain (MvPowerSeries (Fin n) κ) := NoZeroDivisors.to_isDomain _
  let q : Fin (n + 1) → Ideal H := fun j =>
    Ideal.comap ψ (RingHom.ker (killVars (R := κ) {i : Fin n | i.val < j.val}))
  have hq : ∀ j, (q j).IsPrime := fun j => by
    have := RingHom.ker_isPrime (killVars (R := κ) {i : Fin n | i.val < j.val})
    exact Ideal.comap_isPrime _ _
  let p : LTSeries (PrimeSpectrum H) :=
    { length := n
      toFun := fun j => ⟨q j, hq j⟩
      step := by
        intro j
        change (⟨q j.castSucc, hq _⟩ : PrimeSpectrum H) < ⟨q j.succ, hq _⟩
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
        refine lt_of_le_of_ne ?_ ?_
        · exact Ideal.comap_mono (ker_killVars_mono fun i (hi : i.val < j.val) =>
            (show i.val < j.val + 1 by omega))
        · intro e
          change q j.castSucc = q j.succ at e
          have h1 : x j ∈ q j.succ := by
            change ψ (x j) ∈ RingHom.ker _
            rw [hx, RingHom.mem_ker]
            exact killVars_X_of_mem (show j.val < j.val + 1 by omega)
          rw [← e] at h1
          have h2 := h1
          change ψ (x j) ∈ RingHom.ker _ at h2
          rw [hx, RingHom.mem_ker] at h2
          exact killVars_X_ne_zero_of_not_mem (R := κ) (T := {i : Fin n | i.val < (j.castSucc : Fin (n + 1)).val})
            (i := j) (fun h => lt_irrefl j.val (by simpa using h)) h2 }
  have := Order.LTSeries.length_le_krullDim p
  exact this

end Foliation.Curves.Local.Derivations.HenselizationInPolynomialRegularLocal
