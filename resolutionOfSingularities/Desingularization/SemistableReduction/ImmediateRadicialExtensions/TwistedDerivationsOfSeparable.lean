import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TwistedDerivations
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs
open Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {R : Type*} [CommRing R] [Algebra k R] {S : Type*} [CommRing S]

theorem map_twistedPowerSum_succ (π : R →+* S) (a b : R) (x : S) (ha : π a = x) (hb : π b = x) (n : ℕ) :
    π (twistedPowerSum a b (n + 1)) = (n + 1) * x ^ n := by
  induction n with
  | zero => simp [twistedPowerSum]
  | succ n ih =>
    rw [twistedPowerSum, map_add, map_mul, ih, map_pow, ha, hb]; push_cast; ring

theorem exists_twistedDerivation_aeval_eq_mul (F0 : IntermediateField k K) (π : R →+* S) (ι : K →+* S) (Φ Ψ : K →ₐ[k] R)
    (hΦ : ∀ x, π (Φ x) = ι x) (hΨ : ∀ x, π (Ψ x) = ι x) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) (h0 : ∀ x ∈ F0, E x = 0) (α : K)
    (p : F0[X]) : ∃ Q : R, E (aeval α p) = E α * Q ∧ π Q = ι (aeval α (derivative p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Q1, h1, h1'⟩ := hp
    obtain ⟨Q2, h2, h2'⟩ := hq
    exact ⟨Q1 + Q2, by rw [map_add, map_add, h1, h2, mul_add], by
      rw [map_add, h1', h2', derivative_add, map_add, map_add]⟩
  | monomial n a =>
    refine ⟨Φ (a : K) * twistedPowerSum (Φ α) (Ψ α) n, ?_, ?_⟩
    · rw [aeval_monomial, hE, IntermediateField.algebraMap_apply, h0 _ a.2, zero_mul, add_zero,
        twistedDerivation_pow Φ Ψ E hE]
      ring
    · rw [map_mul, hΦ, derivative_monomial, aeval_monomial]
      rcases n with _ | n
      · simp [twistedPowerSum]
      · rw [map_twistedPowerSum_succ π _ _ (ι α) (hΦ α) (hΨ α) n]
        simp only [IntermediateField.algebraMap_apply, Nat.add_sub_cancel, map_mul, map_pow,
          map_natCast]
        push_cast; ring

theorem twistedDerivation_eq_zero_of_isSeparable (F0 : IntermediateField k K) (hsep : ∀ g : K, IsSeparable F0 g)
    (π : R →+* S) (ι : K →+* S) (Φ Ψ : K →ₐ[k] R) (hΦ : ∀ x, π (Φ x) = ι x)
    (hΨ : ∀ x, π (Ψ x) = ι x)
    (hu : ∀ r, π r ≠ 0 → IsUnit r) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) (h0 : ∀ x ∈ F0, E x = 0) (α : K)
    [Nontrivial S] : E α = 0 := by
  obtain ⟨Q, hQ, hQπ⟩ := exists_twistedDerivation_aeval_eq_mul F0 π ι Φ Ψ hΦ hΨ E hE h0 α (minpoly F0 α)
  rw [minpoly.aeval, map_zero] at hQ
  have hd : aeval α (derivative (minpoly F0 α)) ≠ 0 :=
    (hsep α).aeval_derivative_ne_zero (minpoly.aeval F0 α)
  have hQu : IsUnit Q := hu Q (by rw [hQπ]; exact (map_ne_zero ι).2 hd)
  exact (hQu.mul_left_eq_zero).1 hQ.symm

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type*} [Field P] [Algebra k P]

theorem X_pow_mul_mk_coeff_add_eq (f : PowerSeries P) (N : ℕ) (hf : ∀ m < N, PowerSeries.coeff m f = 0) :
    PowerSeries.X ^ N * PowerSeries.mk (fun m => PowerSeries.coeff (m + N) f) = f := by
  ext m
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · simp [Nat.sub_add_cancel h]
  · exact (hf m (not_le.1 h)).symm

noncomputable def shiftedCoeffSub (α β : K →ₐ[k] PowerSeries P) (N : ℕ) : K →ₗ[k] PowerSeries P where
  toFun x := PowerSeries.mk (fun m => PowerSeries.coeff (m + N) (α x - β x))
  map_add' x y := by ext m; simp; ring
  map_smul' c x := by
    ext m
    simp [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, mul_sub]

theorem algHom_ext_of_isSeparable_adjoin (F0 : IntermediateField k K) (hsep : ∀ g : K, IsSeparable F0 g)
    {ι : Type*} (τ : ι → K) (hF0 : F0 = IntermediateField.adjoin k (Set.range τ))
    (α β : K →ₐ[k] PowerSeries P)
    (h0 : ∀ x, PowerSeries.constantCoeff (α x) = PowerSeries.constantCoeff (β x))
    (hτ : ∀ i, α (τ i) = β (τ i)) : α = β := by
  have key : ∀ N x, ∀ m < N, PowerSeries.coeff m (α x) = PowerSeries.coeff m (β x) := by
    intro N
    induction N with
    | zero => intro x m hm; omega
    | succ N ih =>
      have hlow : ∀ x, ∀ m < N, PowerSeries.coeff m (α x - β x) = 0 := by
        intro x m hm; rw [map_sub, ih x m hm, sub_self]
      have hX : ∀ x, PowerSeries.X ^ N * shiftedCoeffSub α β N x = α x - β x := fun x =>
        X_pow_mul_mk_coeff_add_eq _ N (hlow x)
      have hE : ∀ x y, shiftedCoeffSub α β N (x * y) =
          α x * shiftedCoeffSub α β N y + shiftedCoeffSub α β N x * β y := by
        intro x y
        have hXne : (PowerSeries.X : PowerSeries P) ^ N ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
        apply mul_left_cancel₀ hXne
        rw [hX, mul_add, ← mul_assoc, ← mul_assoc, mul_comm _ (α x), mul_assoc, hX, hX, map_mul,
          map_mul]
        ring
      let ι : K →+* P := PowerSeries.constantCoeff.comp (α : K →+* PowerSeries P)
      have hz : ∀ x, shiftedCoeffSub α β N x = 0 := by
        intro x
        refine twistedDerivation_eq_zero_of_isSeparable F0 hsep PowerSeries.constantCoeff ι α β (fun _ => rfl)
          (fun x => (h0 x).symm) ?_ _ hE ?_ x
        · intro r hr
          exact PowerSeries.isUnit_iff_constantCoeff.2 (IsUnit.mk0 _ hr)
        · intro x hx
          rw [hF0] at hx
          exact twistedDerivation_eq_zero_of_mem_adjoin α β _ hE τ (fun i => by
            ext m; simp [shiftedCoeffSub, hτ i]) x hx
      intro x m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact ih x m hm
      · have := congrArg (PowerSeries.coeff 0) (hz x)
        simp only [shiftedCoeffSub, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, zero_add,
          map_zero, map_sub] at this
        exact sub_eq_zero.1 this
  ext x m
  exact key (m + 1) x m (Nat.lt_succ_self m)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs
