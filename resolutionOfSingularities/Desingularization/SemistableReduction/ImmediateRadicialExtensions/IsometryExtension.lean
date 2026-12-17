import Desingularization.SemistableReduction.ImmediateRadicialExtensions.StableArcs

open MvPowerSeries Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

namespace SelfTaylorExpansion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {σ : Type}

def equalizer (ψ₁ ψ₂ : K →ₐ[k] MvPowerSeries σ P) : IntermediateField k K where
  carrier := {x | ψ₁ x = ψ₂ x}
  mul_mem' := by intro a b ha hb; simp_all
  add_mem' := by intro a b ha hb; simp_all
  algebraMap_mem' := by intro c; simp
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : ψ₁ x * ψ₁ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have h2 : ψ₂ x * ψ₂ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc ψ₁ x⁻¹ = ψ₁ x⁻¹ * (ψ₂ x * ψ₂ x⁻¹) := by rw [h2, mul_one]
      _ = (ψ₁ x * ψ₁ x⁻¹) * ψ₂ x⁻¹ := by rw [hx]; ring
      _ = ψ₂ x⁻¹ := by rw [h1, one_mul]

theorem algHom_ext_of_isSeparable_adjoin {n : ℕ} (τ : Fin n → K)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (ψ₁ ψ₂ : K →ₐ[k] MvPowerSeries σ P)
    (h0 : ∀ g, constantCoeff (ψ₁ g) = constantCoeff (ψ₂ g)) (hτ : ∀ i, ψ₁ (τ i) = ψ₂ (τ i)) :
    ψ₁ = ψ₂ := by
  set F0 := IntermediateField.adjoin k (Set.range τ)
  have hF : F0 ≤ equalizer ψ₁ ψ₂ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩; exact hτ i
  refine AlgHom.ext fun g => ?_
  set f := minpoly F0 g
  let ρ : F0 →+* MvPowerSeries σ P := ψ₁.toRingHom.comp (algebraMap F0 K)
  have hρ : ψ₂.toRingHom.comp (algebraMap F0 K) = ρ := by
    exact RingHom.ext fun x => (hF x.2).symm
  have ev : ∀ (ψ : K →ₐ[k] MvPowerSeries σ P), ψ.toRingHom.comp (algebraMap F0 K) = ρ →
      ∀ q : F0[X], ψ (aeval g q) = (q.map ρ).eval (ψ g) := by
    intro ψ hψ q
    rw [Polynomial.eval_map, ← hψ, Polynomial.aeval_def]
    exact Polynomial.hom_eval₂ q (algebraMap F0 K) ψ.toRingHom g
  have hx : (f.map ρ).eval (ψ₁ g) = 0 := by rw [← ev ψ₁ rfl, minpoly.aeval, map_zero]
  have hy : (f.map ρ).eval (ψ₂ g) = 0 := by rw [← ev ψ₂ hρ, minpoly.aeval, map_zero]
  have hd : aeval g (derivative f) ≠ 0 := (hsep g).aeval_derivative_ne_zero (minpoly.aeval F0 g)
  set d := ψ₂ g - ψ₁ g
  obtain ⟨t, ht⟩ := Polynomial.binomExpansion (f.map ρ) (ψ₁ g) d
  have hyx : ψ₁ g + d = ψ₂ g := by simp [d]
  rw [hyx, hy, hx, zero_add] at ht
  have hdu : d * ((derivative (f.map ρ)).eval (ψ₁ g) + t * d) = 0 := by
    rw [ht]; ring
  have hunit : IsUnit ((derivative (f.map ρ)).eval (ψ₁ g) + t * d) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have hd0 : constantCoeff d = 0 := by simp [d, h0 g]
    rw [map_add, map_mul, hd0, mul_zero, add_zero, Polynomial.derivative_map, ← ev ψ₁ rfl]
    intro hc
    apply hd
    exact (RingHom.injective ((constantCoeff (R := P) (σ := σ)).comp ψ₁.toRingHom)) (by simpa using hc)
  have : d = 0 := (hunit.mul_left_eq_zero).mp hdu
  exact (sub_eq_zero.mp this).symm

end
end SelfTaylorExpansion
end Desingularization.SemistableReduction.AlgClosedValuedFields
