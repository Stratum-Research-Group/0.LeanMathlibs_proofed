import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DegreeLocalSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeLocalSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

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

theorem degree_exponentSumAddEquiv_fst_le {σ σ' : Type} [Fintype σ] [Fintype σ'] (D : (σ ⊕ σ') →₀ ℕ) :
    (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' D).1.degree ≤ D.degree := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

theorem degree_exponentSumAddEquiv_snd_le {σ σ' : Type} [Fintype σ] [Fintype σ'] (D : (σ ⊕ σ') →₀ ℕ) :
    (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' D).2.degree ≤ D.degree := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

theorem isDegreeLocal_flattenMapCoeffsAlgHom {σ σ' : Type} [Fintype σ] [Fintype σ'] (τ₁ : K →ₐ[k] MvPowerSeries σ K) :
    IsDegreeLocal (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom (σ' := σ') τ₁) := fun n G => by
  ext D
  by_cases hD : D.degree < n
  · rw [coeff_truncTotal _ hD, coeff_truncTotal _ hD, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.coeff_flattenMapCoeffsAlgHom, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.coeff_flattenMapCoeffsAlgHom, MvPolynomial.coeff_coe,
      coeff_truncTotal _ (lt_of_le_of_lt (degree_exponentSumAddEquiv_snd_le D) hD)]
  · rw [coeff_truncTotal_eq_zero _ (not_lt.1 hD), coeff_truncTotal_eq_zero _ (not_lt.1 hD)]

noncomputable def flattenConstAlgHom (σ σ' : Type) : MvPowerSeries σ K →ₐ[k] MvPowerSeries (σ ⊕ σ') K :=
  { (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenRingHom σ σ' K).comp (C (σ := σ') (R := MvPowerSeries σ K)) with
    commutes' := fun r => by
      show Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C (algebraMap k (MvPowerSeries σ K) r)) = algebraMap k _ r
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten_C_C _ }

theorem flattenConstAlgHom_apply {σ σ' : Type} (G : MvPowerSeries σ K) : flattenConstAlgHom (k := k) σ σ' G = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C G) := rfl

theorem isDegreeLocal_flattenConstAlgHom {σ σ' : Type} [Fintype σ] [Fintype σ'] : IsDegreeLocal (flattenConstAlgHom (k := k) (K := K) σ σ') := fun n G => by
  classical
  ext D
  by_cases hD : D.degree < n
  · rw [coeff_truncTotal _ hD, coeff_truncTotal _ hD, flattenConstAlgHom_apply, flattenConstAlgHom_apply, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.coeff_flatten, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.coeff_flatten,
      coeff_C, coeff_C]
    split_ifs
    · rw [MvPolynomial.coeff_coe, coeff_truncTotal _ (lt_of_le_of_lt (degree_exponentSumAddEquiv_fst_le D) hD)]
    · rfl
  · rw [coeff_truncTotal_eq_zero _ (not_lt.1 hD), coeff_truncTotal_eq_zero _ (not_lt.1 hD)]

theorem flatten_C_X {σ σ' : Type} (j : σ) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C (X j : MvPowerSeries σ K) : MvPowerSeries σ' (MvPowerSeries σ K)) = X (Sum.inl j) := by
  classical
  ext d
  rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.coeff_flatten, coeff_X, coeff_C]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' d).2 = 0 ∧ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' d).1 = Finsupp.single j 1 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp
    · rintro ⟨h2, h1⟩
      apply (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' d).2 = 0 <;> by_cases h1 : (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv σ σ' d).1 = Finsupp.single j 1 <;>
    simp_all [coeff_X]

section
variable (p : LocalPresentation vk K)

noncomputable def groupLawInverse (i : Fin p.N) : MvPowerSeries (Fin p.N) K :=
  if p.ε i then -X i * (1 + C p.T * X i)⁻¹ else -X i

theorem inverseDeformation_eq_subst (f : K) : inverseDeformation p f = subst (groupLawInverse p) (p.τ f) := rfl

theorem constantCoeff_one_add_radius_mul_X (i : Fin p.N) : constantCoeff (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) = 1 := by simp

theorem constantCoeff_groupLawInverse (i : Fin p.N) : constantCoeff (groupLawInverse p i) = 0 := by
  unfold groupLawInverse; split_ifs <;> simp

theorem hasSubst_groupLawInverse : HasSubst (groupLawInverse p) := hasSubst_of_constantCoeff_zero (constantCoeff_groupLawInverse p)

theorem groupLawInverse_eq_neg_X_mul_inv {i : Fin p.N} (h : p.ε i = true) : groupLawInverse p i = -X i * (1 + C p.T * X i)⁻¹ := by simp [groupLawInverse, h]

theorem groupLawInverse_eq_neg_X {i : Fin p.N} (h : p.ε i = false) : groupLawInverse p i = -X i := by simp [groupLawInverse, h]

theorem X_add_groupLawInverse_add_radius_mul_eq_zero {i : Fin p.N} (h : p.ε i = true) : X i + groupLawInverse p i + C p.T * X i * groupLawInverse p i = 0 := by
  have hu := MvPowerSeries.inv_mul_cancel (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) (by rw [constantCoeff_one_add_radius_mul_X]; exact one_ne_zero)
  rw [groupLawInverse_eq_neg_X_mul_inv p h]
  linear_combination (-X i) * hu

theorem X_add_groupLawInverse_eq_zero {i : Fin p.N} (h : p.ε i = false) : X i + groupLawInverse p i = 0 := by
  rw [groupLawInverse_eq_neg_X p h]; ring

theorem apply_groupLawInverse_eq_X (φ : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K) (hX : ∀ i, φ (X i) = groupLawInverse p i)
    (hT : φ (C p.T) = C p.T) (i : Fin p.N) : φ (groupLawInverse p i) = X i := by
  by_cases h : p.ε i = true
  · have hc : constantCoeff (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ≠ 0 := by rw [constantCoeff_one_add_radius_mul_X]; exact one_ne_zero
    have hu := MvPowerSeries.inv_mul_cancel _ hc
    have hu' := MvPowerSeries.mul_inv_cancel _ hc
    set u : MvPowerSeries (Fin p.N) K := 1 + C p.T * X i with hudef
    have e1 : 1 + C p.T * groupLawInverse p i = u⁻¹ := by
      rw [groupLawInverse_eq_neg_X_mul_inv p h]; linear_combination (-1 : MvPowerSeries (Fin p.N) K) * hu
    have e2 : (u⁻¹)⁻¹ = u := by
      rw [MvPowerSeries.inv_eq_iff_mul_eq_one (by rw [constantCoeff_inv, constantCoeff_one_add_radius_mul_X, inv_one]; exact one_ne_zero)]
      exact hu'
    conv_lhs => rw [groupLawInverse_eq_neg_X_mul_inv p h]
    rw [map_mul, map_neg, hX, map_inv_of_constantCoeff_ne_zero φ hc, map_add, map_one, map_mul, hT, hX, e1, e2, groupLawInverse_eq_neg_X_mul_inv p h]
    linear_combination (X i) * hu
  · have h' : p.ε i = false := by simpa using h
    rw [groupLawInverse_eq_neg_X p h', map_neg, hX, groupLawInverse_eq_neg_X p h', neg_neg]

noncomputable def inverseSubstAlgHom : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K :=
  (substAlgHom (hasSubst_groupLawInverse p)).restrictScalars k

theorem inverseSubstAlgHom_apply (F : MvPowerSeries (Fin p.N) K) : inverseSubstAlgHom p F = subst (groupLawInverse p) F := by
  simp [inverseSubstAlgHom]

theorem inverseSubstAlgHom_C (f : K) : inverseSubstAlgHom p (C f) = C f := by rw [inverseSubstAlgHom_apply, subst_C]

theorem inverseSubstAlgHom_X (i : Fin p.N) : inverseSubstAlgHom p (X i) = groupLawInverse p i := by rw [inverseSubstAlgHom_apply, subst_X (hasSubst_groupLawInverse p)]

theorem inverseSubstAlgHom_expansion (f : K) : inverseSubstAlgHom p (p.τ f) = inverseDeformation p f := by rw [inverseSubstAlgHom_apply, inverseDeformation_eq_subst]

theorem inverseSubstAlgHom_inverseSubstAlgHom (F : MvPowerSeries (Fin p.N) K) : inverseSubstAlgHom p (inverseSubstAlgHom p F) = F := by
  have hs : ∀ i, subst (groupLawInverse p) (groupLawInverse p i) = X i := fun i => by
    rw [← inverseSubstAlgHom_apply]; exact apply_groupLawInverse_eq_X p (inverseSubstAlgHom p) (inverseSubstAlgHom_X p) (inverseSubstAlgHom_C p p.T) i
  rw [inverseSubstAlgHom_apply, inverseSubstAlgHom_apply, subst_comp_subst_apply (hasSubst_groupLawInverse p) (hasSubst_groupLawInverse p)]
  simp_rw [hs]
  exact congrFun subst_self F

noncomputable def sumElimXInverse : Fin p.N ⊕ Fin p.N → MvPowerSeries (Fin p.N) K := Sum.elim X (groupLawInverse p)

theorem constantCoeff_sumElimXInverse (i : Fin p.N ⊕ Fin p.N) : constantCoeff (sumElimXInverse p i) = 0 := by
  cases i <;> simp [sumElimXInverse, constantCoeff_groupLawInverse]

theorem hasSubst_sumElimXInverse : HasSubst (sumElimXInverse p) := hasSubst_of_constantCoeff_zero (constantCoeff_sumElimXInverse p)

noncomputable def substMapAlgHom : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K :=
  ((substAlgHom (hasSubst_sumElimXInverse p)).restrictScalars k).comp (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom (σ' := Fin p.N) p.τ)

theorem substMapAlgHom_apply (F : MvPowerSeries (Fin p.N) K) : substMapAlgHom p F = subst (sumElimXInverse p) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom p.τ F) := by
  simp [substMapAlgHom, coe_substAlgHom]

theorem substMapAlgHom_X (i : Fin p.N) : substMapAlgHom p (X i) = groupLawInverse p i := by
  rw [substMapAlgHom_apply, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom_X, subst_X (hasSubst_sumElimXInverse p)]; rfl

theorem substMapAlgHom_C (f : K) : substMapAlgHom p (C f) = p.τ f := by
  let Θ : MvPowerSeries (Fin p.N) K →ₐ[k] MvPowerSeries (Fin p.N) K :=
    ((substAlgHom (hasSubst_sumElimXInverse p)).restrictScalars k).comp (flattenConstAlgHom (Fin p.N) (Fin p.N))
  have hΘ : ∀ G, Θ G = subst (sumElimXInverse p) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten (C G)) := fun G => by simp [Θ, coe_substAlgHom, flattenConstAlgHom_apply]
  have hd : IsDegreeLocal Θ := by
    have : (Θ : MvPowerSeries (Fin p.N) K → MvPowerSeries (Fin p.N) K) = subst (sumElimXInverse p) ∘ flattenConstAlgHom (k := k) (Fin p.N) (Fin p.N) :=
      funext fun G => by rw [hΘ]; rfl
    rw [this]; exact isDegreeLocal_comp (isDegreeLocal_subst (constantCoeff_sumElimXInverse p)) isDegreeLocal_flattenConstAlgHom
  have hid : ∀ G, Θ G = G := eq_of_isDegreeLocal (φ₂ := AlgHom.id k _) hd isDegreeLocal_id
    (fun a => by rw [hΘ, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flatten_C_C, subst_C]; rfl)
    (fun j => by rw [hΘ, flatten_C_X, subst_X (hasSubst_sumElimXInverse p)]; rfl)
  rw [substMapAlgHom_apply, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom_C, ← hΘ, hid]

theorem substMapAlgHom_expansion (hG : p.HasGroupLaw) (f : K) : substMapAlgHom p (p.τ f) = C f := by
  have hl : ∀ i, subst (sumElimXInverse p) ((X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) = 0 := by
    intro i
    rw [← coe_substAlgHom (hasSubst_sumElimXInverse p)]
    by_cases h : p.ε i = true
    · rw [if_pos h]
      simp only [map_add, map_mul, substAlgHom_X, sumElimXInverse, Sum.elim_inl, Sum.elim_inr]
      rw [coe_substAlgHom, subst_C]
      exact X_add_groupLawInverse_add_radius_mul_eq_zero p h
    · rw [if_neg h]
      simp only [map_add, add_zero, substAlgHom_X, sumElimXInverse, Sum.elim_inl, Sum.elim_inr]
      exact X_add_groupLawInverse_eq_zero p (by simpa using h)
  have hlaw : HasSubst (fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) :=
    hasSubst_of_constantCoeff_zero fun i => by split_ifs <;> simp
  rw [substMapAlgHom_apply, ← Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.composeExpansions_eq_flattenMapCoeffsAlgHom, hG f, subst_comp_subst_apply hlaw (hasSubst_sumElimXInverse p)]
  simp_rw [hl]
  rw [show (fun _ : Fin p.N => (0 : MvPowerSeries (Fin p.N) K)) = 0 from rfl, subst_zero_eq_C_constantCoeff, p.id0]
  simp

theorem substMapAlgHom_C_radius : substMapAlgHom p (C p.T) = C p.T := by rw [substMapAlgHom_C, p.expansion_radius]

theorem isDegreeLocal_substMapAlgHom : IsDegreeLocal (substMapAlgHom p) := by
  have : (substMapAlgHom p : MvPowerSeries (Fin p.N) K → MvPowerSeries (Fin p.N) K) = subst (sumElimXInverse p) ∘ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.flattenMapCoeffsAlgHom (σ' := Fin p.N) p.τ :=
    funext fun F => substMapAlgHom_apply p F
  rw [this]; exact isDegreeLocal_comp (isDegreeLocal_subst (constantCoeff_sumElimXInverse p)) (isDegreeLocal_flattenMapCoeffsAlgHom _)

theorem substMapAlgHom_substMapAlgHom (hG : p.HasGroupLaw) (F : MvPowerSeries (Fin p.N) K) : substMapAlgHom p (substMapAlgHom p F) = F := by
  have hd : IsDegreeLocal ((substMapAlgHom p).comp (substMapAlgHom p)) := by rw [AlgHom.coe_comp]; exact isDegreeLocal_comp (isDegreeLocal_substMapAlgHom p) (isDegreeLocal_substMapAlgHom p)
  have := eq_of_isDegreeLocal (φ₂ := AlgHom.id k _) hd isDegreeLocal_id
    (fun f => by rw [AlgHom.comp_apply, substMapAlgHom_C, substMapAlgHom_expansion p hG]; rfl)
    (fun i => by rw [AlgHom.comp_apply, substMapAlgHom_X, apply_groupLawInverse_eq_X p (substMapAlgHom p) (substMapAlgHom_X p) (substMapAlgHom_C_radius p)]; rfl) F
  exact this
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeLocalSubstitution
