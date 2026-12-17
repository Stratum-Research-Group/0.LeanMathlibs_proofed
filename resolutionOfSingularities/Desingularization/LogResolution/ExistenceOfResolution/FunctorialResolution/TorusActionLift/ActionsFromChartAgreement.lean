import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.SmoothCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionsFromChartAgreement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.eval₂_inv_coaction_eq_C {A : Type u} [CommRing A] (ρ : A →+* A[T;T⁻¹])
    (hcu : ∀ a : A, (ρ a).coeff.sum (fun _ x => x) = a)
    (hca : ∀ (a : A) (l : ℤ), ρ ((ρ a).coeff l) = AddMonoidAlgebra.single l ((ρ a).coeff l)) (a : A) :
    eval₂ ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit A)⁻¹ (ρ a) = C a := by
  conv_lhs => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eq_sum_C_mul_T (ρ a)]
  rw [map_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentPolynomial_C_eq_sum_coeff ρ hcu hca a]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval₂_C_mul_T, hca, single_eq_C_mul_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit_inv_zpow, mul_assoc, ← T_add, add_neg_cancel, T_zero,
    mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.action_of_chartAgreement : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionOfChartAgreement.{u} := by
  intro X' W' c' pr' act' τ' hc hG hK
  obtain ⟨hcov, -, hcu, hca, -, -⟩ := hc
  have hA1 : ∀ U ∈ c'.charts, pr' ⁻¹ᵁ U.1 ≤ act' ⁻¹ᵁ U.1 := by
    intro U hU x hx
    have htop : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' U) ⁻¹ᵁ U.1 = ⊤ := by
      have hs : U.2.fromSpec ⁻¹ᵁ U.1 = ⊤ := IsAffineOpen.fromSpec_preimage_self (hU := U.2)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hs, Scheme.Hom.preimage_top,
        Scheme.Hom.preimage_top]
    have : (⟨x, hx⟩ : (pr' ⁻¹ᵁ U.1).toScheme) ∈ ((pr' ⁻¹ᵁ U.1).ι ≫ act') ⁻¹ᵁ U.1 := by
      rw [hK U hU, htop]
      trivial
    exact this
  have hF : ∀ U ∈ c'.charts, (hG U).1.fromSpec ≫ act' =
      Spec.map (CommRingCat.ofHom ((eval₂ (pr'.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ U.1))).comp (c'.coaction U))) ≫
        U.2.fromSpec := by
    intro U hU
    rw [← IsAffineOpen.isoSpec_inv_ι, Category.assoc, hK U hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isoSpec_inv_comp_chartAction]
  have hP : ∀ U : X'.affineOpens, (hG U).1.fromSpec ≫ pr' =
      Spec.map (CommRingCat.ofHom ((eval₂ (pr'.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ U.1))).comp C)) ≫ U.2.fromSpec := by
    intro U
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec pr' U.2 (hG U).1 le_rfl, Scheme.Hom.appLE_eq_app]
    congr 2
    apply CommRingCat.hom_ext
    exact RingHom.ext fun b => by simp [eval₂_C]
  have hA2 : ∀ U ∈ c'.charts, act' ⁻¹ᵁ U.1 ≤ pr' ⁻¹ᵁ U.1 := by
    intro U hU x hx
    obtain ⟨U'', hU'', hx''⟩ := hcov (pr'.base x)
    have hxr : x ∈ Set.range (hG U'').1.fromSpec.base := by
      rw [(hG U'').1.range_fromSpec]
      exact hx''
    obtain ⟨y, rfl⟩ := hxr
    let E := RingEquiv.ofBijective _ (hG U'').2
    let s : Γ(W', pr' ⁻¹ᵁ U''.1) →+* Γ(W', pr' ⁻¹ᵁ U''.1) :=
      E.toRingHom.comp ((eval₂ (c'.coaction U'') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit _)⁻¹).comp E.symm.toRingHom)
    have e3 : Spec.map (CommRingCat.ofHom s) ≫ (hG U'').1.fromSpec ≫ pr' = (hG U'').1.fromSpec ≫ act' := by
      rw [hP, hF U'' hU'', ← Category.assoc, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      refine RingHom.ext fun b => ?_
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply, s]
      have : E.symm (eval₂ (pr'.app U''.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ U''.1)) (C b)) = C b := E.symm_apply_apply (C b)
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
      rw [this, eval₂_C]
      rfl
    have e4 : Spec.map (CommRingCat.ofHom s) ≫ (hG U'').1.fromSpec ≫ act' = (hG U'').1.fromSpec ≫ pr' := by
      rw [hP, hF U'' hU'', ← Category.assoc, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      refine RingHom.ext fun b => ?_
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply, s]
      have : E.symm (eval₂ (pr'.app U''.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ U''.1)) (c'.coaction U'' b)) = c'.coaction U'' b :=
        E.symm_apply_apply _
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
      rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.eval₂_inv_coaction_eq_C (c'.coaction U'') (hcu U'' hU'') (hca U'' hU'')]
      rfl
    have h1 : y ∈ ((hG U'').1.fromSpec ≫ act') ⁻¹ᵁ U.1 := hx
    rw [← e3, Scheme.Hom.comp_preimage] at h1
    have h2 : y ∈ Spec.map (CommRingCat.ofHom s) ⁻¹ᵁ (((hG U'').1.fromSpec ≫ act') ⁻¹ᵁ U.1) := hA1 U hU h1
    rw [← Scheme.Hom.comp_preimage, e4] at h2
    exact h2
  intro U hU
  have heq : act' ⁻¹ᵁ U.1 = pr' ⁻¹ᵁ U.1 := le_antisymm (hA2 U hU) (hA1 U hU)
  refine ⟨heq, (hG U).1, (hG U).2, fun f => ?_⟩
  have e5 : Spec.map (CommRingCat.ofHom ((eval₂ (pr'.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ U.1))).comp (c'.coaction U))) =
      Spec.map (act'.appLE U.1 (pr' ⁻¹ᵁ U.1) (hA1 U hU)) := by
    have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec (hU := U.2)
    rw [← cancel_mono U.2.fromSpec, ← hF U hU]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec act' U.2 (hG U).1 (hA1 U hU)).symm
  have e6 := congrArg (fun g => g.hom f) (Spec.map_injective e5)
  simp only [CommRingCat.hom_ofHom, RingHom.comp_apply] at e6
  rw [e6]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionsFromChartAgreement
