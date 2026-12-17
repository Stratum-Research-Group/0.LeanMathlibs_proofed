import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.Specialization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.PointOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.FunctionFieldPoints
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S]
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)
variable {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] (L : Type u) [Field L] [Algebra B L]
  [IsFractionRing B L]
variable (P' : Spec (CommRingCat.of B) ⟶ S)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage : S := P'.base (genericPoint (Spec (CommRingCat.of B)))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage : S := P'.base (IsLocalRing.closedPoint B)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPoint_specializes_closedPoint : genericPoint (Spec (CommRingCat.of B)) ⤳ IsLocalRing.closedPoint B :=
  (genericPoint_spec (Spec (CommRingCat.of B))).specializes (Set.mem_univ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage_specializes : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P' ⤳ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P' := P'.base.hom.map_specializes (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPoint_specializes_closedPoint (B := B))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.instIsDomainOf : IsDomain (CommRingCat.of B) := ‹IsDomain B›

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.instAlgebraFunctionField : Algebra B (Spec (CommRingCat.of B)).functionField :=
  instAlgebraCarrierFunctionFieldSpec (CommRingCat.of B)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.instIsFractionRingFunctionField : IsFractionRing B (Spec (CommRingCat.of B)).functionField :=
  functionField_isFractionRing_of_affine (CommRingCat.of B)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.functionFieldEquiv : (Spec (CommRingCat.of B)).functionField ≃ₐ[B] L :=
  IsLocalization.algEquiv (nonZeroDivisors B) _ L

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField : S.presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') →+* L :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.functionFieldEquiv L).toRingHom.comp (P'.stalkMap (genericPoint (Spec (CommRingCat.of B)))).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField_eq_zero_iff (a : S.presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField L P' a = 0 ↔ ¬ IsUnit a := by
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField L P' a = 0 ↔ (P'.stalkMap (genericPoint (Spec (CommRingCat.of B)))).hom a = 0 := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField, RingHom.comp_apply]
    exact map_eq_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.functionFieldEquiv L).injective
  rw [h1, ← isUnit_map_iff (P'.stalkMap (genericPoint (Spec (CommRingCat.of B)))).hom a,
    isUnit_iff_ne_zero, not_not]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkMap_closedPoint_eq (a : S.presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')) :
    (P'.stalkMap (IsLocalRing.closedPoint B)).hom a =
      (StructureSheaf.toStalk (CommRingCat.of B) (IsLocalRing.closedPoint B)).hom
        ((Scheme.stalkClosedPointTo P').hom a) := by
  rw [← stalkClosedPointIso_inv]
  simp only [Scheme.stalkClosedPointTo, CommRingCat.hom_comp, RingHom.comp_apply]
  exact (Iso.hom_inv_id_apply (stalkClosedPointIso (CommRingCat.of B)) _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField_specializes (a : S.presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField L P' ((S.presheaf.stalkSpecializes (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage_specializes P')).hom a) =
      algebraMap B L ((Scheme.stalkClosedPointTo P').hom a) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField, RingHom.comp_apply]
  rw [Scheme.Hom.stalkSpecializes_stalkMap_apply P' _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPoint_specializes_closedPoint (B := B)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkMap_closedPoint_eq]
  have e := congrArg (fun f => f.hom ((Scheme.stalkClosedPointTo P').hom a))
    (StructureSheaf.toStalk_stalkSpecializes (R := CommRingCat.of B) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPoint_specializes_closedPoint (B := B)))
  erw [e]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.functionFieldEquiv L).commutes _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkClosedPointTo_germ_top (g : Γ(S, ⊤)) :
    (Scheme.stalkClosedPointTo P').hom ((S.presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') trivial).hom g) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom (P'.appTop g) := by
  rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo P' ⊤ trivial]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, eqToHom_op, eqToHom_map]
  rfl

end
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S]
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)
variable {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] (L : Type u) [Field L] [Algebra B L]
  [IsFractionRing B L]
variable (P' : Spec (CommRingCat.of B) ⟶ S)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField : M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') →+* L :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField L P').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkEquivPoint M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')).symm.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_eval (b : S.presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M L P' ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') b, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point M b⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField L P' b := by
  have e : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') b, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point M b⟩ : M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkEquivPoint M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') b := rfl
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
    RingEquiv.symm_apply_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_eq_zero_iff (x : M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M L P' x = 0 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) (x : K) := by
  obtain ⟨b, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkEquivPoint M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')).surjective x
  have e : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkEquivPoint M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') b : M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') b := rfl
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkEquivPoint M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') b = ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') b, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point M b⟩ := rfl
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff, e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_eval]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField_eq_zero_iff L P' b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.mem_generic_of_mem_closed {f : K} (hf : f ∈ M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')) : f ∈ M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.modelPoint_le_of_specializes M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage_specializes P') hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_closed (a : S.presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a ∈ M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M L P' ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a, h⟩ = algebraMap B L ((Scheme.stalkClosedPointTo P').hom a) := by
  have e : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a, h⟩ : M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) =
      ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') ((S.presheaf.stalkSpecializes (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage_specializes P')).hom a), _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point M _⟩ :=
    Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.eval_stalkSpecializes M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage_specializes P') a).symm
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_eval, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField_specializes]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.FunctionFieldPoints
