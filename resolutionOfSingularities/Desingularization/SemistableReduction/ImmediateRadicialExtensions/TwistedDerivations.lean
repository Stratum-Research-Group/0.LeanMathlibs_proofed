import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeightedCoefficients

open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {R : Type*} [CommRing R] [Algebra k R]

def twistedPowerSum (a b : R) : ℕ → R
  | 0 => 0
  | n + 1 => a * twistedPowerSum a b n + b ^ n

theorem twistedDerivation_pow (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) (α : K) (n : ℕ) :
    E (α ^ n) = E α * twistedPowerSum (Φ α) (Ψ α) n := by
  have h1 : E 1 = 0 := by
    have := hE 1 1; simp only [mul_one, map_one, one_mul] at this
    have h2 : E 1 + E 1 = E 1 + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  induction n with
  | zero => simp [twistedPowerSum, h1]
  | succ n ih => rw [pow_succ', hE, ih, twistedPowerSum, map_pow]; ring

theorem map_twistedPowerSum_succ (π : R →+* K) (a b : R) (x : K) (ha : π a = x) (hb : π b = x) (n : ℕ) :
    π (twistedPowerSum a b (n + 1)) = (n + 1) * x ^ n := by
  induction n with
  | zero => simp [twistedPowerSum]
  | succ n ih =>
    rw [twistedPowerSum, map_add, map_mul, ih, map_pow, ha, hb]; push_cast; ring

theorem exists_twistedDerivation_aeval_eq_mul_derivative (F0 : IntermediateField k K) (π : R →+* K) (Φ Ψ : K →ₐ[k] R)
    (hΦ : ∀ x, π (Φ x) = x) (hΨ : ∀ x, π (Ψ x) = x) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) (h0 : ∀ x ∈ F0, E x = 0) (α : K)
    (p : F0[X]) : ∃ Q : R, E (aeval α p) = E α * Q ∧ π Q = aeval α (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Q1, h1, h1'⟩ := hp
    obtain ⟨Q2, h2, h2'⟩ := hq
    exact ⟨Q1 + Q2, by rw [map_add, map_add, h1, h2, mul_add], by
      rw [map_add, h1', h2', derivative_add, map_add]⟩
  | monomial n a =>
    refine ⟨Φ (a : K) * twistedPowerSum (Φ α) (Ψ α) n, ?_, ?_⟩
    · rw [aeval_monomial, hE, IntermediateField.algebraMap_apply, h0 _ a.2, zero_mul, add_zero,
        twistedDerivation_pow Φ Ψ E hE]
      ring
    · rw [map_mul, hΦ, derivative_monomial, aeval_monomial]
      rcases n with _ | n
      · simp [twistedPowerSum]
      · rw [map_twistedPowerSum_succ π _ _ α (hΦ α) (hΨ α) n]
        simp only [IntermediateField.algebraMap_apply, Nat.add_sub_cancel]
        push_cast; ring

theorem twistedDerivation_eq_zero_of_isSeparable (F0 : IntermediateField k K) (hsep : ∀ g : K, IsSeparable F0 g)
    (π : R →+* K) (Φ Ψ : K →ₐ[k] R) (hΦ : ∀ x, π (Φ x) = x) (hΨ : ∀ x, π (Ψ x) = x)
    (hu : ∀ r, π r ≠ 0 → IsUnit r) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) (h0 : ∀ x ∈ F0, E x = 0) (α : K) :
    E α = 0 := by
  obtain ⟨Q, hQ, hQπ⟩ := exists_twistedDerivation_aeval_eq_mul_derivative F0 π Φ Ψ hΦ hΨ E hE h0 α (minpoly F0 α)
  rw [minpoly.aeval, map_zero] at hQ
  have hd : aeval α (derivative (minpoly F0 α)) ≠ 0 :=
    (hsep α).aeval_derivative_ne_zero (minpoly.aeval F0 α)
  have hQu : IsUnit Q := hu Q (by rw [hQπ]; exact hd)
  exact (hQu.mul_left_eq_zero).1 hQ.symm

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {R : Type*} [CommRing R] [Algebra k R]

theorem twistedDerivation_map_one (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) : E 1 = 0 := by
  have := hE 1 1; simp only [mul_one, map_one, one_mul] at this
  have h2 : E 1 + E 1 = E 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

def twistedDerivationKernel (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) : Subalgebra k K where
  carrier := {x | E x = 0}
  mul_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) => show E (a * b) = 0 by
    rw [hE, ha, hb]; ring
  add_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) => show E (a + b) = 0 by
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => show E (algebraMap k K c) = 0 by
    rw [Algebra.algebraMap_eq_smul_one, E.map_smul, twistedDerivation_map_one Φ Ψ E hE, smul_zero]

theorem twistedDerivation_eq_zero_of_mem_adjoin [Nontrivial R] (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) {ι : Type*} (τ : ι → K)
    (hτ : ∀ i, E (τ i) = 0) : ∀ x ∈ IntermediateField.adjoin k (Set.range τ), E x = 0 := by
  let Z := (twistedDerivationKernel Φ Ψ E hE).toIntermediateField (fun x (hx : E x = 0) => by
    show E x⁻¹ = 0
    by_cases hx0 : x = 0
    · simp [hx0]
    have := hE x x⁻¹
    rw [mul_inv_cancel₀ hx0, twistedDerivation_map_one Φ Ψ E hE, hx, zero_mul, add_zero] at this
    exact ((IsUnit.mk0 x hx0).map Φ).mul_right_eq_zero.1 this.symm)
  have hle : IntermediateField.adjoin k (Set.range τ) ≤ Z :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hτ i)
  exact fun x hx => hle hx

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
