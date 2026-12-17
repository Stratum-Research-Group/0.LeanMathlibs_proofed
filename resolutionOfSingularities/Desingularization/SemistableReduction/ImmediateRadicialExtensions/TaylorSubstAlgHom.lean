import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SubstSumAndPerturbation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

theorem apply_algebraMap_eq_C (θ : K →ₐ[k] PowerSeries K) (c : k) :
    θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := by
  rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]; rfl

theorem doubleExpansionRingHom_algebraMap (θ : K →ₐ[k] PowerSeries K) (c : k) :
    doubleExpansionRingHom θ (algebraMap k K c) = algebraMap k (MvPowerSeries (Option Unit) K) c := by
  ext x
  rw [coeff_doubleExpansionRingHom, apply_algebraMap_eq_C, MvPowerSeries.algebraMap_apply, coeff_C, PowerSeries.coeff_C]
  by_cases h0 : x none = 0
  · rw [if_pos h0, apply_algebraMap_eq_C, PowerSeries.coeff_C]
    by_cases h1 : x (some ()) = 0
    · rw [if_pos h1, if_pos]; ext o; rcases o with _ | ⟨⟨⟩⟩ <;> simp [h0, h1]
    · rw [if_neg h1, if_neg]; intro hx; apply h1; rw [hx]; rfl
  · rw [if_neg h0, if_neg]
    · simp
    · intro hx; apply h0; rw [hx]; rfl

noncomputable def doubleExpansionAlgHom (θ : K →ₐ[k] PowerSeries K) : K →ₐ[k] MvPowerSeries (Option Unit) K :=
  { doubleExpansionRingHom θ with commutes' := doubleExpansionRingHom_algebraMap θ }

theorem taylorExpansionRingHom_algebraMap (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (c : k) :
    taylorExpansionRingHom θ T (algebraMap k K c) = C (algebraMap k K c) := by
  ext x
  rw [coeff_taylorExpansionRingHom, apply_algebraMap_eq_C, PowerSeries.coeff_C, coeff_C]
  by_cases h0 : x none = 0
  · rw [if_pos h0, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    by_cases h1 : x.some = 0
    · rw [if_pos h1, if_pos]
      rw [← optionElim_apply_none_some x, h0, h1]; ext o; cases o <;> simp
    · rw [if_neg h1, if_neg]; rintro rfl; exact h1 (by simp)
  · rw [if_neg h0, if_neg, map_zero]
    · simp
    · rintro rfl; exact h0 (by simp)

noncomputable def taylorSubstAlgHom (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) :
    K →ₐ[k] MvPowerSeries (Option Unit) K :=
  { (substAlgHom (hasSubst_substSumAndPerturbation hε0)).toRingHom.comp (taylorExpansionRingHom θ T) with
    commutes' := fun c => by
      show (substAlgHom (hasSubst_substSumAndPerturbation hε0)) (taylorExpansionRingHom θ T (algebraMap k K c)) = _
      have h : (C (algebraMap k K c) : MvPowerSeries (Option (Fin n)) K) =
          algebraMap K _ (algebraMap k K c) := by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [taylorExpansionRingHom_algebraMap, h, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
        MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] }

theorem taylorSubstAlgHom_apply (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (g : K) :
    taylorSubstAlgHom θ T hε0 g = taylorSubst θ T ε g := by
  show (substAlgHom (hasSubst_substSumAndPerturbation hε0)) (taylorExpansionRingHom θ T g) = _
  rw [coe_substAlgHom]; rfl

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

theorem constantCoeff_doubleExpansionRingHom (θ : K →ₐ[k] PowerSeries K) (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (x : K) :
    constantCoeff (doubleExpansionRingHom θ x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_doubleExpansionRingHom]; simp only [Finsupp.coe_zero, Pi.zero_apply]
  rw [hθc, hθc]

theorem constantCoeff_taylorSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (hTc : ∀ x, constantCoeff (T x) = x)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (x : K) :
    constantCoeff (taylorSubst θ T ε x) = x := by
  classical
  rw [taylorSubst, constantCoeff_subst (hasSubst_substSumAndPerturbation hε0), finsum_eq_single _ 0]
  · simp [coeff_taylorExpansionRingHom, hθc, hTc]
  · intro D hD
    have hdeg : 0 < D.degree := by
      rcases Nat.eq_zero_or_pos D.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff D).1 h) hD
      · exact h
    rw [← coeff_zero_eq_constantCoeff_apply, hasOrderGE_degree_finsupp_prod_pow _ (hasOrderGE_one_substSumAndPerturbation hε0) D 0 (by simpa using hdeg),
      smul_zero]

theorem doubleExpansionRingHom_eq_taylorSubst_of_eq_on_range (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (hTc : ∀ x, constantCoeff (T x) = x)
    {τ : Fin n → K} (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (h : ∀ i, doubleExpansionRingHom θ (τ i) = taylorSubst θ T ε (τ i)) (g : K) : doubleExpansionRingHom θ g = taylorSubst θ T ε g := by
  let E : K →ₗ[k] MvPowerSeries (Option Unit) K :=
    (doubleExpansionAlgHom θ).toLinearMap - (taylorSubstAlgHom θ T hε0).toLinearMap
  have hEv : ∀ x, E x = doubleExpansionRingHom θ x - taylorSubst θ T ε x := fun x => by
    simp only [E, LinearMap.sub_apply, AlgHom.toLinearMap_apply, taylorSubstAlgHom_apply]; rfl
  have hE : ∀ x y, E (x * y) = doubleExpansionAlgHom θ x * E y + E x * taylorSubstAlgHom θ T hε0 y := by
    intro x y
    have hm : taylorSubst θ T ε (x * y) = taylorSubst θ T ε x * taylorSubst θ T ε y := by
      rw [← taylorSubstAlgHom_apply θ T hε0, map_mul, taylorSubstAlgHom_apply, taylorSubstAlgHom_apply]
    rw [hEv, hEv, hEv, map_mul, hm, taylorSubstAlgHom_apply]
    show doubleExpansionRingHom θ x * doubleExpansionRingHom θ y - taylorSubst θ T ε x * taylorSubst θ T ε y = doubleExpansionRingHom θ x * (doubleExpansionRingHom θ y - taylorSubst θ T ε y) +
      (doubleExpansionRingHom θ x - taylorSubst θ T ε x) * taylorSubst θ T ε y
    ring
  have h0 : ∀ i, E (τ i) = 0 := fun i => by rw [hEv, h i, sub_self]
  have hadj := twistedDerivation_eq_zero_of_mem_adjoin (doubleExpansionAlgHom θ) (taylorSubstAlgHom θ T hε0) E hE τ h0
  have hz := twistedDerivation_eq_zero_of_isSeparable _ hsep constantCoeff (doubleExpansionAlgHom θ) (taylorSubstAlgHom θ T hε0)
    (fun x => constantCoeff_doubleExpansionRingHom θ hθc x) (fun x => by rw [taylorSubstAlgHom_apply]; exact constantCoeff_taylorSubst θ T hθc hTc hε0 x)
    (fun r hr => MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hr)) E hE hadj g
  rw [hEv] at hz
  exact sub_eq_zero.1 hz

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
