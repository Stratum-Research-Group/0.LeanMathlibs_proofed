import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.SmoothCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LiftsFromPullbackActions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.NormalizedBlowupUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ActionsFromLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartAgreement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction_isOpenMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActionOpenMap.{u} := by
  intro X' W' c' pr' τ' hc hG U' hU'
  obtain ⟨-, -, hcu, hca, -, -⟩ := hc
  obtain ⟨hA, hB⟩ := hG U'
  have h2 : Smooth (Spec.map (CommRingCat.ofHom (c'.coaction U'))) :=
    HasRingHomProperty.Spec_iff.mpr
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.coaction_smooth (c'.coaction U') (hcu U' hU') (hca U' hU'))
  have h3 : IsOpenImmersion U'.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec (hU := U'.2)
  let E := RingEquiv.ofBijective _ hB
  have hE : IsIso (Spec.map (CommRingCat.ofHom
      (E : Γ(X', U'.1)[T;T⁻¹] →+* Γ(W', pr' ⁻¹ᵁ U'.1)))) :=
    inferInstanceAs (IsIso (Spec.map E.toCommRingCatIso.hom))
  have hT : IsIso (pr' ⁻¹ᵁ U'.1).toSpecΓ := inferInstanceAs (IsIso hA.isoSpec.hom)
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' U' = (pr' ⁻¹ᵁ U'.1).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (E : Γ(X', U'.1)[T;T⁻¹] →+* Γ(W', pr' ⁻¹ᵁ U'.1))) ≫
      Spec.map (CommRingCat.ofHom (c'.coaction U')) ≫ U'.2.fromSpec := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction, ← Spec.map_comp_assoc]
    rfl
  have : UniversallyOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' U') := by
    rw [e]
    infer_instance
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' U').isOpenMap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.pulledActionChartAgreement_of (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActionOver.{u}) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionComapEffectiveCartier.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.PulledActionChartAgreement.{u} := by
  intro X X' W W' c c' ν K pr act τ pr' act' νW hc hc' hh hNB hK hA hG hR hp ha U' hU'
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) c' U' ≫ ν = (pr' ⁻¹ᵁ U'.1).ι ≫ νW ≫ act :=
    hO c c' ν pr act τ pr' νW hc hc' hh hA hG hp U' hU'
  have h2 : ((pr' ⁻¹ᵁ U'.1).ι ≫ act') ≫ ν = (pr' ⁻¹ᵁ U'.1).ι ≫ νW ≫ act := by
    rw [Category.assoc, ha.w]
  have hopen := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction_isOpenMap c' pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) hc' hG U' hU'
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.normalizedBlowup_lift_unique ν K ((pr' ⁻¹ᵁ U'.1).ι ≫ act') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) c' U') inferInstance hNB
    (h2.trans h1.symm) ?_ ?_
  · rw [h2]
    exact hC ν K pr act τ pr' νW hNB hK hG hp _
  · intro O hO'
    exact hO'.preimage hopen

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.pullbackIsAction_of (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionOfChartAgreement.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.PulledActionChartAgreement.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.PullbackIsAction.{u} := by
  intro X X' W W' c c' ν K pr act τ pr' act' νW hc hc' hh hNB hK' hA hG hR hp ha
  exact hS c' pr' act' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) hc' hG
    (hK c c' ν K pr act τ pr' act' νW hc hc' hh hNB hK' hA hG hR hp ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.tower_lifts_of_chartAgreement_of_over_of_cartier {p : ℕ} [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionOfChartAgreement.{u}) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActionOver.{u})
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionComapEffectiveCartier.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerActionLifts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.tower_lifts_of_pullbackIsAction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.pullbackIsAction_of hS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.pulledActionChartAgreement_of hO hC))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartAgreement
