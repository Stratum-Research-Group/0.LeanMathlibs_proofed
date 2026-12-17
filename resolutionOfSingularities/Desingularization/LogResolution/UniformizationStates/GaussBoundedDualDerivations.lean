import Desingularization.LogResolution.UniformizationStates.NormalizedJacobianInverse
open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}

theorem weightedValue_le_gaussNorm (θ : K →ₐ[k] PowerSeries K) {ρ : ℝ≥0} {g : K} (hg : WeightedCoeffTendsToZero v ρ (θ g)) (m : ℕ) :
    weightedValue v ρ (θ g) m ≤ gaussNorm v θ ρ g := by
  obtain ⟨B, _, hB⟩ := exists_weightedValue_le_of_weightedCoeffTendsToZero hg
  exact le_ciSup (f := fun m => v (familyCoeff θ m g) * ρ ^ m) ⟨B, by rintro _ ⟨m, rfl⟩; exact hB m⟩ m

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}

theorem weightedCoeffBoundedUpToDegree_sub_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    {ρ c0' : ℝ≥0} (hc1 : c0' ≤ 1) {a h : K} (ha : ConstantCoeffStrictlyDominates v ρ (θ a)) (hh : ConstantCoeffStrictlyDominates v ρ (θ h))
    (hga : ∀ l m, v (coeff m (θ (coeff l (θ a))) - ((m + l).choose l : K) *
      coeff (m + l) (θ a)) * ρ ^ (m + l) ≤ c0' * v a)
    (hgh : ∀ l m, v (coeff m (θ (coeff l (θ h))) - ((m + l).choose l : K) *
      coeff (m + l) (θ h)) * ρ ^ (m + l) ≤ c0' * v h) (d : ℕ) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (a / h) - shiftedTaylorSubst θ T (fun _ => 0) (a / h)) (c0' * v (a / h)) d := by
  have hh0 := ne_zero_of_constantCoeffStrictlyDominates hc hh
  let Θ : K →+* MvPowerSeries (Option Unit) K := substSumRingHom.comp θ.toRingHom
  have hΘ : ∀ g, Θ g = shiftedTaylorSubst θ T (fun _ => 0) g := fun g => by
    show substSumRingHom (θ g) = _; rw [substSumRingHom_apply, shiftedTaylorSubst_zero_eq_substSum θ T hTc]
  have hΘc : ∀ g, MvPowerSeries.constantCoeff (Θ g) = g := fun g => by
    rw [hΘ]; exact constantCoeff_shiftedTaylorSubst θ T hc hTc (by simp) g
  have hτs := constantCoeffStrictlyDominates_div θ hc ha hh
  have key := weightedCoeffBoundedUpToDegree_sub_of_mul_eq (v := v) (ρ := ρ) (iteratedTaylorRingHom θ) Θ hc1 (τ := a / h) (a := a) (h := h) (div_mul_cancel₀ a hh0) hh0
    (constantCoeff_iteratedTaylorRingHom θ hc) hΘc
    (fun d => by
      rw [hΘ, shiftedTaylorSubst_zero_eq_substSum θ T hTc]
      exact weightedCoeffBoundedUpToDegree_substSum (fun m => by have := weightedValue_le_of_constantCoeffStrictlyDominates hτs m; rwa [hc] at this) d)
    ⟨substSum (θ h)⁻¹, by
      rw [hΘ, shiftedTaylorSubst_zero_eq_substSum θ T hTc, ← substSum_mul, PowerSeries.mul_inv_cancel, substSum_one]
      rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact hh0,
     fun d => weightedCoeffBoundedUpToDegree_substSum (fun m => by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, weightedValue_inv_zero_eq, hc]
      · have := (constantCoeffStrictlyDominates_inv hh).2 m hm; rw [weightedValue_inv_zero_eq, hc] at this; exact this.le) d⟩
    (fun d => by rw [hΘ]; exact weightedCoeffBoundedUpToDegree_iteratedTaylorRingHom_sub θ T hTc a hga d)
    (fun d => by rw [hΘ]; exact weightedCoeffBoundedUpToDegree_iteratedTaylorRingHom_sub θ T hTc h hgh d) d
  rwa [hΘ] at key

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap
