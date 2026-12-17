import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.EvalVectorBounds
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

theorem theta_algebraMap (θ : K →ₐ[k] PowerSeries K) (c : k) :
    θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := by
  rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]; rfl

theorem phi_algebraMap (θ : K →ₐ[k] PowerSeries K) (c : k) :
    phiRingHom θ (algebraMap k K c) = algebraMap k (MvPowerSeries (Option Unit) K) c := by
  ext x
  rw [coeff_phi, theta_algebraMap, MvPowerSeries.algebraMap_apply, coeff_C, PowerSeries.coeff_C]
  by_cases h0 : x none = 0
  · rw [if_pos h0, theta_algebraMap, PowerSeries.coeff_C]
    by_cases h1 : x (some ()) = 0
    · rw [if_pos h1, if_pos]; ext o; rcases o with _ | ⟨⟨⟩⟩ <;> simp [h0, h1]
    · rw [if_neg h1, if_neg]; intro hx; apply h1; rw [hx]; rfl
  · rw [if_neg h0, if_neg]
    · simp
    · intro hx; apply h0; rw [hx]; rfl

noncomputable def phiAlgHom (θ : K →ₐ[k] PowerSeries K) : K →ₐ[k] MvPowerSeries (Option Unit) K :=
  { phiRingHom θ with commutes' := phi_algebraMap θ }

theorem u_algebraMap (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (c : k) :
    unitRingHom θ T (algebraMap k K c) = C (algebraMap k K c) := by
  ext x
  rw [coeff_u, theta_algebraMap, PowerSeries.coeff_C, coeff_C]
  by_cases h0 : x none = 0
  · rw [if_pos h0, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    by_cases h1 : x.some = 0
    · rw [if_pos h1, if_pos]
      rw [← option_elim_some_none x, h0, h1]; ext o; cases o <;> simp
    · rw [if_neg h1, if_neg]; rintro rfl; exact h1 (by simp)
  · rw [if_neg h0, if_neg, map_zero]
    · simp
    · rintro rfl; exact h0 (by simp)

noncomputable def psiAlgHom (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) :
    K →ₐ[k] MvPowerSeries (Option Unit) K :=
  { (substAlgHom (hasSubst_evalVector hε0)).toRingHom.comp (unitRingHom θ T) with
    commutes' := fun c => by
      show (substAlgHom (hasSubst_evalVector hε0)) (unitRingHom θ T (algebraMap k K c)) = _
      have h : (C (algebraMap k K c) : MvPowerSeries (Option (Fin n)) K) =
          algebraMap K _ (algebraMap k K c) := by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [u_algebraMap, h, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
        MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] }

theorem psi_apply (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (g : K) :
    psiAlgHom θ T hε0 g = psiRingHom θ T ε g := by
  show (substAlgHom (hasSubst_evalVector hε0)) (unitRingHom θ T g) = _
  rw [coe_substAlgHom]; rfl

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

theorem constantCoeff_phi (θ : K →ₐ[k] PowerSeries K) (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (x : K) :
    constantCoeff (phiRingHom θ x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_phi]; simp only [Finsupp.coe_zero, Pi.zero_apply]
  rw [hθc, hθc]

theorem constantCoeff_psi (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (hTc : ∀ x, constantCoeff (T x) = x)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (x : K) :
    constantCoeff (psiRingHom θ T ε x) = x := by
  classical
  rw [psiRingHom, constantCoeff_subst (hasSubst_evalVector hε0), finsum_eq_single _ 0]
  · simp [coeff_u, hθc, hTc]
  · intro D hD
    have hdeg : 0 < D.degree := by
      rcases Nat.eq_zero_or_pos D.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff D).1 h) hD
      · exact h
    rw [← coeff_zero_eq_constantCoeff_apply, order_monomialPow _ (order_evalVector hε0) D 0 (by simpa using hdeg),
      smul_zero]

theorem phi_eq_psi (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (hTc : ∀ x, constantCoeff (T x) = x)
    {τ : Fin n → K} (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (h : ∀ i, phiRingHom θ (τ i) = psiRingHom θ T ε (τ i)) (g : K) : phiRingHom θ g = psiRingHom θ T ε g := by
  let E : K →ₗ[k] MvPowerSeries (Option Unit) K :=
    (phiAlgHom θ).toLinearMap - (psiAlgHom θ T hε0).toLinearMap
  have hEv : ∀ x, E x = phiRingHom θ x - psiRingHom θ T ε x := fun x => by
    simp only [E, LinearMap.sub_apply, AlgHom.toLinearMap_apply, psi_apply]; rfl
  have hE : ∀ x y, E (x * y) = phiAlgHom θ x * E y + E x * psiAlgHom θ T hε0 y := by
    intro x y
    have hm : psiRingHom θ T ε (x * y) = psiRingHom θ T ε x * psiRingHom θ T ε y := by
      rw [← psi_apply θ T hε0, map_mul, psi_apply, psi_apply]
    rw [hEv, hEv, hEv, map_mul, hm, psi_apply]
    show phiRingHom θ x * phiRingHom θ y - psiRingHom θ T ε x * psiRingHom θ T ε y = phiRingHom θ x * (phiRingHom θ y - psiRingHom θ T ε y) +
      (phiRingHom θ x - psiRingHom θ T ε x) * psiRingHom θ T ε y
    ring
  have h0 : ∀ i, E (τ i) = 0 := fun i => by rw [hEv, h i, sub_self]
  have hadj := adjoin_twist (phiAlgHom θ) (psiAlgHom θ T hε0) E hE τ h0
  have hz := twist_zero _ hsep constantCoeff (phiAlgHom θ) (psiAlgHom θ T hε0)
    (fun x => constantCoeff_phi θ hθc x) (fun x => by rw [psi_apply]; exact constantCoeff_psi θ T hθc hTc hε0 x)
    (fun r hr => MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hr)) E hE hadj g
  rw [hEv] at hz
  exact sub_eq_zero.1 hz

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
