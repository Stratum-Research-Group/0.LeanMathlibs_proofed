import Desingularization.LogResolution.UniformizationStates.ShiftSubstitutionBounds
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

theorem apply_algebraMap_eq_C (θ : K →ₐ[k] PowerSeries K) (c : k) :
    θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := by
  rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]; rfl

theorem composedTaylorRingHom_algebraMap (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (c : k) :
    composedTaylorRingHom θ T (algebraMap k K c) = C (algebraMap k K c) := by
  ext x
  rw [coeff_composedTaylorRingHom, apply_algebraMap_eq_C, PowerSeries.coeff_C, coeff_C]
  by_cases h0 : x none = 0
  · rw [if_pos h0, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    by_cases h1 : x.some = 0
    · rw [if_pos h1, if_pos]
      rw [← optionElim_none_some_eq_self x, h0, h1]; ext o; cases o <;> simp
    · rw [if_neg h1, if_neg]; rintro rfl; exact h1 (by simp)
  · rw [if_neg h0, if_neg, map_zero]
    · simp
    · rintro rfl; exact h0 (by simp)

noncomputable def shiftedTaylorAlgHom (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) :
    K →ₐ[k] MvPowerSeries (Option Unit) K :=
  { (substAlgHom (hasSubst_shiftSubstMap hε0)).toRingHom.comp (composedTaylorRingHom θ T) with
    commutes' := fun c => by
      show (substAlgHom (hasSubst_shiftSubstMap hε0)) (composedTaylorRingHom θ T (algebraMap k K c)) = _
      have h : (C (algebraMap k K c) : MvPowerSeries (Option (Fin n)) K) =
          algebraMap K _ (algebraMap k K c) := by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [composedTaylorRingHom_algebraMap, h, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
        MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] }

theorem shiftedTaylorAlgHom_apply (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (g : K) :
    shiftedTaylorAlgHom θ T hε0 g = shiftedTaylorSubst θ T ε g := by
  show (substAlgHom (hasSubst_shiftSubstMap hε0)) (composedTaylorRingHom θ T g) = _
  rw [coe_substAlgHom]; rfl

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

theorem constantCoeff_iteratedTaylorRingHom (θ : K →ₐ[k] PowerSeries K) (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (x : K) :
    constantCoeff (iteratedTaylorRingHom θ x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_iteratedTaylorRingHom]; simp only [Finsupp.coe_zero, Pi.zero_apply]
  rw [hθc, hθc]

theorem constantCoeff_shiftedTaylorSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (hTc : ∀ x, constantCoeff (T x) = x)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (x : K) :
    constantCoeff (shiftedTaylorSubst θ T ε x) = x := by
  classical
  rw [shiftedTaylorSubst, constantCoeff_subst (hasSubst_shiftSubstMap hε0), finsum_eq_single _ 0]
  · simp [coeff_composedTaylorRingHom, hθc, hTc]
  · intro D hD
    have hdeg : 0 < D.degree := by
      rcases Nat.eq_zero_or_pos D.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff D).1 h) hD
      · exact h
    rw [← coeff_zero_eq_constantCoeff_apply, hasOrderAtLeast_degree_finsuppProd_pow _ (hasOrderAtLeast_one_shiftSubstMap hε0) D 0 (by simpa using hdeg),
      smul_zero]

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap
