import Desingularization.FunctorialResolution.LocalizedKernels.KernelsAtPoints
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.LocalKernelBound
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.GlobalCenterLocalizes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenterLocalizes_of_singularImage_closed (hSC : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u}) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.GlobalCenterLocalizes.{u} := by
  intro k _ _ p _ _ s j R J _ hOK V ξ h
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety V
  have : Finite {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ} := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.genericUnresolvedPoints_finite R V (hSC k p s j R V)).to_subtype
  have := _root_.Desingularization.FunctorialResolution.LocalizedKernels.flat_fromSpecStalk V.variety.X ξ
  have : Flat (pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ)) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip inferInstance
  have hself : ∀ h' : R.IsGenericUnresolvedPoint V ξ, (Scheme.Hom.ker ((J V ξ h').center.subschemeι ≫ pullback.fst ((R.tower V).p j)
      (V.variety.X.fromSpecStalk ξ))).comap (pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ)) = (J V ξ h).center :=
    fun h' => _root_.Desingularization.FunctorialResolution.LocalizedKernels.comap_ker_localized_same_point _ ξ _
  have hother : ∀ (ξ' : V.variety.X) (h' : R.IsGenericUnresolvedPoint V ξ'), ξ' ≠ ξ → (Scheme.Hom.ker ((J V ξ' h').center.subschemeι ≫
      pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ'))).comap
        (pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ)) = ⊤ := by
    intro ξ' h' e
    exact _root_.Desingularization.FunctorialResolution.LocalizedKernels.comap_ker_localized_other_point _ ξ ξ' _ (hOK V ξ' h').1.subset (fun hs => e (h.2 ξ' h'.1 hs))
  have hinf := _root_.Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.comap_iInf_of_finite (pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ))
    (fun ξ' : {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ} => Scheme.Hom.ker ((J V ξ'.1 ξ'.2).center.subschemeι ≫
      pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ'.1)))
  change (⨅ ξ' : {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ}, Scheme.Hom.ker ((J V ξ'.1 ξ'.2).center.subschemeι ≫
      pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ'.1))).comap
        (pullback.fst ((R.tower V).p j) (V.variety.X.fromSpecStalk ξ)) = (J V ξ h).center
  rw [hinf]
  refine le_antisymm ?_ (le_iInf ?_)
  · exact (iInf_le _ (⟨ξ, h⟩ : {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ})).trans (hself h).le
  rintro ⟨ξ', h'⟩
  by_cases e : ξ' = ξ
  · subst e
    exact (hself h').ge
  · exact (hother ξ' h' e).symm ▸ le_top

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.GlobalCenterLocalizes
