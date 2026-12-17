import Desingularization.SemistableReduction.PolydiscInvariance.DegreeLocalMaps
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries Desingularization.SemistableReduction.BallFamilies.FlattenSeries
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem map_inv_of_constantCoeff_ne_zero {σ τ : Type} (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries τ K) {u : MvPowerSeries σ K}
    (hu : constantCoeff u ≠ 0) : φ u⁻¹ = (φ u)⁻¹ := by
  have h1 : φ u * φ u⁻¹ = 1 := by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ hu, map_one]
  have h2 : constantCoeff (φ u) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one h2, mul_comm]; exact h1

theorem isDegreeLocal_id {σ : Type} [Finite σ] : IsDegreeLocal (id : MvPowerSeries σ K → MvPowerSeries σ K) := fun n F => by
  ext d
  by_cases hd : d.degree < n
  · rw [coeff_truncTotal _ hd, coeff_truncTotal _ hd]
    simp only [id, MvPolynomial.coeff_coe, coeff_truncTotal _ hd]
  · rw [coeff_truncTotal_eq_zero _ (not_lt.1 hd), coeff_truncTotal_eq_zero _ (not_lt.1 hd)]

theorem degree_sumExponentAddEquiv_fst_le {σ σ' : Type} [Fintype σ] [Fintype σ'] (D : (σ ⊕ σ') →₀ ℕ) :
    (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' D).1.degree ≤ D.degree := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

theorem degree_sumExponentAddEquiv_snd_le {σ σ' : Type} [Fintype σ] [Fintype σ'] (D : (σ ⊕ σ') →₀ ℕ) :
    (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' D).2.degree ≤ D.degree := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

theorem isDegreeLocal_flattenMapAlgHom {σ σ' : Type} [Fintype σ] [Fintype σ'] (τ₁ : K →ₐ[k] MvPowerSeries σ K) :
    IsDegreeLocal (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom (σ' := σ') τ₁) := fun n G => by
  ext D
  by_cases hD : D.degree < n
  · rw [coeff_truncTotal _ hD, coeff_truncTotal _ hD, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.coeff_flattenMapAlgHom, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.coeff_flattenMapAlgHom, MvPolynomial.coeff_coe,
      coeff_truncTotal _ (lt_of_le_of_lt (degree_sumExponentAddEquiv_snd_le D) hD)]
  · rw [coeff_truncTotal_eq_zero _ (not_lt.1 hD), coeff_truncTotal_eq_zero _ (not_lt.1 hD)]

noncomputable def flattenConstAlgHom (σ σ' : Type) : MvPowerSeries σ K →ₐ[k] MvPowerSeries (σ ⊕ σ') K :=
  { (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenRingHom σ σ' K).comp (C (σ := σ') (R := MvPowerSeries σ K)) with
    commutes' := fun r => by
      show Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C (algebraMap k (MvPowerSeries σ K) r)) = algebraMap k _ r
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      exact Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten_C_C _ }

theorem flattenConstAlgHom_apply {σ σ' : Type} (G : MvPowerSeries σ K) : flattenConstAlgHom (k := k) σ σ' G = Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C G) := rfl

theorem isDegreeLocal_flattenConstAlgHom {σ σ' : Type} [Fintype σ] [Fintype σ'] : IsDegreeLocal (flattenConstAlgHom (k := k) (K := K) σ σ') := fun n G => by
  classical
  ext D
  by_cases hD : D.degree < n
  · rw [coeff_truncTotal _ hD, coeff_truncTotal _ hD, flattenConstAlgHom_apply, flattenConstAlgHom_apply, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.coeff_flatten, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.coeff_flatten,
      coeff_C, coeff_C]
    split_ifs
    · rw [MvPolynomial.coeff_coe, coeff_truncTotal _ (lt_of_le_of_lt (degree_sumExponentAddEquiv_fst_le D) hD)]
    · rfl
  · rw [coeff_truncTotal_eq_zero _ (not_lt.1 hD), coeff_truncTotal_eq_zero _ (not_lt.1 hD)]

theorem flatten_C_X {σ σ' : Type} (j : σ) : Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C (X j : MvPowerSeries σ K) : MvPowerSeries σ' (MvPowerSeries σ K)) = X (Sum.inl j) := by
  classical
  ext d
  rw [Desingularization.SemistableReduction.BallFamilies.FlattenSeries.coeff_flatten, coeff_X, coeff_C]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' d).2 = 0 ∧ (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' d).1 = Finsupp.single j 1 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp
    · rintro ⟨h2, h1⟩
      apply (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' d).2 = 0 <;> by_cases h1 : (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv σ σ' d).1 = Finsupp.single j 1 <;>
    simp_all [coeff_X]

section
variable (p : LocalPresentation k K)

noncomputable def groupInverse (i : Fin p.N) : MvPowerSeries (Fin p.N) K :=
  if p.ε i then -X i * (1 + C p.T * X i)⁻¹ else -X i

theorem inverseSeries_eq_subst (f : K) : inverseSeries p f = subst (groupInverse p) (p.τ f) := rfl

theorem constantCoeff_one_add_C_mul_X (i : Fin p.N) : constantCoeff (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) = 1 := by simp

theorem constantCoeff_groupInverse (i : Fin p.N) : constantCoeff (groupInverse p i) = 0 := by
  unfold groupInverse; split_ifs <;> simp

theorem hasSubst_groupInverse : HasSubst (groupInverse p) := hasSubst_of_constantCoeff_zero (constantCoeff_groupInverse p)

theorem groupInverse_of_multiplicative {i : Fin p.N} (h : p.ε i = true) : groupInverse p i = -X i * (1 + C p.T * X i)⁻¹ := by simp [groupInverse, h]

theorem groupInverse_of_not_multiplicative {i : Fin p.N} (h : p.ε i = false) : groupInverse p i = -X i := by simp [groupInverse, h]

theorem X_add_groupInverse_add_mul_eq_zero {i : Fin p.N} (h : p.ε i = true) : X i + groupInverse p i + C p.T * X i * groupInverse p i = 0 := by
  have hu := MvPowerSeries.inv_mul_cancel (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) (by rw [constantCoeff_one_add_C_mul_X]; exact one_ne_zero)
  rw [groupInverse_of_multiplicative p h]
  linear_combination (-X i) * hu

theorem X_add_groupInverse_eq_zero {i : Fin p.N} (h : p.ε i = false) : X i + groupInverse p i = 0 := by
  rw [groupInverse_of_not_multiplicative p h]; ring

theorem map_groupInverse_eq_X (φ : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K) (hX : ∀ i, φ (X i) = groupInverse p i)
    (hT : φ (C p.T) = C p.T) (i : Fin p.N) : φ (groupInverse p i) = X i := by
  by_cases h : p.ε i = true
  · have hc : constantCoeff (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ≠ 0 := by rw [constantCoeff_one_add_C_mul_X]; exact one_ne_zero
    have hu := MvPowerSeries.inv_mul_cancel _ hc
    have hu' := MvPowerSeries.mul_inv_cancel _ hc
    set u : MvPowerSeries (Fin p.N) K := 1 + C p.T * X i with hudef
    have e1 : 1 + C p.T * groupInverse p i = u⁻¹ := by
      rw [groupInverse_of_multiplicative p h]; linear_combination (-1 : MvPowerSeries (Fin p.N) K) * hu
    have e2 : (u⁻¹)⁻¹ = u := by
      rw [MvPowerSeries.inv_eq_iff_mul_eq_one (by rw [constantCoeff_inv, constantCoeff_one_add_C_mul_X, inv_one]; exact one_ne_zero)]
      exact hu'
    conv_lhs => rw [groupInverse_of_multiplicative p h]
    rw [map_mul, map_neg, hX, map_inv_of_constantCoeff_ne_zero φ hc, map_add, map_one, map_mul, hT, hX, e1, e2, groupInverse_of_multiplicative p h]
    linear_combination (X i) * hu
  · have h' : p.ε i = false := by simpa using h
    rw [groupInverse_of_not_multiplicative p h', map_neg, hX, groupInverse_of_not_multiplicative p h', neg_neg]

noncomputable def inverseSubstAlgHom : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K :=
  (substAlgHom (hasSubst_groupInverse p)).restrictScalars k

theorem inverseSubstAlgHom_apply (F : MvPowerSeries (Fin p.N) K) : inverseSubstAlgHom p F = subst (groupInverse p) F := by
  simp [inverseSubstAlgHom]

theorem inverseSubstAlgHom_C (f : K) : inverseSubstAlgHom p (C f) = C f := by rw [inverseSubstAlgHom_apply, subst_C]

theorem inverseSubstAlgHom_X (i : Fin p.N) : inverseSubstAlgHom p (X i) = groupInverse p i := by rw [inverseSubstAlgHom_apply, subst_X (hasSubst_groupInverse p)]

theorem inverseSubstAlgHom_expand (f : K) : inverseSubstAlgHom p (p.τ f) = inverseSeries p f := by rw [inverseSubstAlgHom_apply, inverseSeries_eq_subst]

theorem inverseSubstAlgHom_inverseSubstAlgHom (F : MvPowerSeries (Fin p.N) K) : inverseSubstAlgHom p (inverseSubstAlgHom p F) = F := by
  have hs : ∀ i, subst (groupInverse p) (groupInverse p i) = X i := fun i => by
    rw [← inverseSubstAlgHom_apply]; exact map_groupInverse_eq_X p (inverseSubstAlgHom p) (inverseSubstAlgHom_X p) (inverseSubstAlgHom_C p p.T) i
  rw [inverseSubstAlgHom_apply, inverseSubstAlgHom_apply, subst_comp_subst_apply (hasSubst_groupInverse p) (hasSubst_groupInverse p)]
  simp_rw [hs]
  exact congrFun subst_self F

noncomputable def pairWithInverse : Fin p.N ⊕ Fin p.N → MvPowerSeries (Fin p.N) K := Sum.elim X (groupInverse p)

theorem constantCoeff_pairWithInverse (i : Fin p.N ⊕ Fin p.N) : constantCoeff (pairWithInverse p i) = 0 := by
  cases i <;> simp [pairWithInverse, constantCoeff_groupInverse]

theorem hasSubst_pairWithInverse : HasSubst (pairWithInverse p) := hasSubst_of_constantCoeff_zero (constantCoeff_pairWithInverse p)

noncomputable def inverseSubstAfterMap : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K :=
  ((substAlgHom (hasSubst_pairWithInverse p)).restrictScalars k).comp (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom (σ' := Fin p.N) p.τ)

theorem inverseSubstAfterMap_apply (F : MvPowerSeries (Fin p.N) K) : inverseSubstAfterMap p F = subst (pairWithInverse p) (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom p.τ F) := by
  simp [inverseSubstAfterMap, coe_substAlgHom]

theorem inverseSubstAfterMap_X (i : Fin p.N) : inverseSubstAfterMap p (X i) = groupInverse p i := by
  rw [inverseSubstAfterMap_apply, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_X, subst_X (hasSubst_pairWithInverse p)]; rfl

theorem inverseSubstAfterMap_C (f : K) : inverseSubstAfterMap p (C f) = p.τ f := by
  let Θ : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K :=
    ((substAlgHom (hasSubst_pairWithInverse p)).restrictScalars k).comp (flattenConstAlgHom (Fin p.N) (Fin p.N))
  have hΘ : ∀ G, Θ G = subst (pairWithInverse p) (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten (C G)) := fun G => by simp [Θ, coe_substAlgHom, flattenConstAlgHom_apply]
  have hd : IsDegreeLocal Θ := by
    have : (Θ : MvPowerSeries (Fin p.N) K → MvPowerSeries (Fin p.N) K) = subst (pairWithInverse p) ∘ flattenConstAlgHom (k := k) (Fin p.N) (Fin p.N) :=
      funext fun G => by rw [hΘ]; rfl
    rw [this]; exact isDegreeLocal_comp (isDegreeLocal_subst (constantCoeff_pairWithInverse p)) isDegreeLocal_flattenConstAlgHom
  have hid : ∀ G, Θ G = G := eq_of_isDegreeLocal (φ₂ := AlgHom.id k _) hd isDegreeLocal_id
    (fun a => by rw [hΘ, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flatten_C_C, subst_C]; rfl)
    (fun j => by rw [hΘ, flatten_C_X, subst_X (hasSubst_pairWithInverse p)]; rfl)
  rw [inverseSubstAfterMap_apply, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_C, ← hΘ, hid]

theorem inverseSubstAfterMap_expand (hG : p.IsGroupLaw) (f : K) : inverseSubstAfterMap p (p.τ f) = C f := by
  have hl : ∀ i, subst (pairWithInverse p) ((X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) = 0 := by
    intro i
    rw [← coe_substAlgHom (hasSubst_pairWithInverse p)]
    by_cases h : p.ε i = true
    · rw [if_pos h]
      simp only [map_add, map_mul, substAlgHom_X, pairWithInverse, Sum.elim_inl, Sum.elim_inr]
      rw [coe_substAlgHom, subst_C]
      exact X_add_groupInverse_add_mul_eq_zero p h
    · rw [if_neg h]
      simp only [map_add, add_zero, substAlgHom_X, pairWithInverse, Sum.elim_inl, Sum.elim_inr]
      exact X_add_groupInverse_eq_zero p (by simpa using h)
  have hlaw : HasSubst (fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) :=
    hasSubst_of_constantCoeff_zero fun i => by split_ifs <;> simp
  rw [inverseSubstAfterMap_apply, ← Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom, hG f, subst_comp_subst_apply hlaw (hasSubst_pairWithInverse p)]
  simp_rw [hl]
  rw [show (fun _ : Fin p.N => (0 : MvPowerSeries (Fin p.N) K)) = 0 from rfl, subst_zero_eq_C_constantCoeff, p.id0]
  simp

theorem inverseSubstAfterMap_C_radius : inverseSubstAfterMap p (C p.T) = C p.T := by rw [inverseSubstAfterMap_C, p.expand_radius]

theorem isDegreeLocal_inverseSubstAfterMap : IsDegreeLocal (inverseSubstAfterMap p) := by
  have : (inverseSubstAfterMap p : MvPowerSeries (Fin p.N) K → MvPowerSeries (Fin p.N) K) = subst (pairWithInverse p) ∘ Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom (σ' := Fin p.N) p.τ :=
    funext fun F => inverseSubstAfterMap_apply p F
  rw [this]; exact isDegreeLocal_comp (isDegreeLocal_subst (constantCoeff_pairWithInverse p)) (isDegreeLocal_flattenMapAlgHom _)

theorem inverseSubstAfterMap_inverseSubstAfterMap (hG : p.IsGroupLaw) (F : MvPowerSeries (Fin p.N) K) : inverseSubstAfterMap p (inverseSubstAfterMap p F) = F := by
  have hd : IsDegreeLocal ((inverseSubstAfterMap p).comp (inverseSubstAfterMap p)) := by rw [AlgHom.coe_comp]; exact isDegreeLocal_comp (isDegreeLocal_inverseSubstAfterMap p) (isDegreeLocal_inverseSubstAfterMap p)
  have := eq_of_isDegreeLocal (φ₂ := AlgHom.id k _) hd isDegreeLocal_id
    (fun f => by rw [AlgHom.comp_apply, inverseSubstAfterMap_C, inverseSubstAfterMap_expand p hG]; rfl)
    (fun i => by rw [AlgHom.comp_apply, inverseSubstAfterMap_X, map_groupInverse_eq_X p (inverseSubstAfterMap p) (inverseSubstAfterMap_X p) (inverseSubstAfterMap_C_radius p)]; rfl) F
  exact this
end

end Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution
