import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.BlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.CentersAndColorPreimages
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.InitialColor
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.ProjectionsAndColors
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.TowerPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.UnresolvedLocus
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.AppendedStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtensionFromSteps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.tower_extension_of_ingredients (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hSC : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u}) (h2 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.GlobalCenterLocalizes.{u})
    (h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.GlobalCenterSmoothPullback.{u}) (hN : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.ExceptionalColorsPullback.{u}) (hL : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.NormalCrossingsOverGenericPoints.{u})
    (hSB : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.SingularImageSubsetNonNormalCrossings.{u}) (hBC : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.NonNormalCrossingsSubsetBoundary.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.TowerExtensionExists.{u} := by
  intro k _ _ p _ _ s j R J hC hOK
  have hcl : ∀ V, IsClosed (R.unresolvedLocus V) := fun V => hSC k p s j R V
  have hsb : ∀ V, R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V := fun V => hSB k p s j R V
  have hsc : ∀ V, R.unresolvedLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V := fun V => (hsb V).trans (hBC k s V)
  have h2' := h2 k p s j R J hC hOK
  have h3' : ∀ (V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J W = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.stageMap a j) :=
    fun V W a => h3 k p s j R J hC hOK V W a
  let R' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s (j + 1) :=
    { tower := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J
      tower_admissible := fun V => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isAdmissibleTower_extendedTower R J hOK h2' V (hcl V) (hsb V) (hBC k s V)
      tower_pullback := fun V W a => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower_isTowerPullback R J hOK a (h3' V W a)
        (fun m => hN k p s j R J hC hOK V W a _ _ _ _ _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J W) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupMap_isPullback R J a (h3' V W a)) m)
        (hcl V) (hsc V) (hcl W) (hsc W)
      nonNormalCrossingsLocus_subset_image_center := fun V _ => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.nonNormalCrossingsLocus_subset_image_center R J hGS hOK h2' V (hcl V) }
  refine ⟨R', fun V => ⟨fun i hi => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) hi, ?_, ?_, ?_, ?_, ?_⟩, fun V => ⟨?_, ?_⟩⟩
  · intro i hi
    exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_le V hi).symm
  · intro i hi
    show (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).π i ≫ _ = _
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.proj_of_lt V hi, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro i hi
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_of_lt V hi
  · intro i hi n
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_le V hi n
  · exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.center_self V
  · exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.unresolvedLocus_subset R J hGS hOK h2' V (hcl V)
  · intro ξ hξ
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isNormalCrossingsAt_over_generic R J hGS (fun V ξ h b hb => hL k p s j R J hC hOK V _ _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V) ξ h b hb) V ξ hξ

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtensionFromSteps
