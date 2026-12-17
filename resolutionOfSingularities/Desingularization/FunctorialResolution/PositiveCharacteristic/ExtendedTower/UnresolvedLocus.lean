import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.BlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.ProjectionsAndColors
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.TowerPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.AppendedStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StrictTransformsAndReindexing
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.TowerExtension.NonRegularLocus
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.UnresolvedLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

noncomputable section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isNormalCrossingsAt_off_center (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hOK : J.IsAdmissible)
    (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (hoff : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V b ∉ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)))
    (hgood : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower V).Y j) ((R.tower V).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V b)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V)) (V.ideal.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j)) b := by
  let U : ((R.tower V).Y j).Opens := ⟨((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j))ᶜ,
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support.isClosed.isOpen_compl⟩
  have : IsIso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ∣_ U) :=
    _root_.Desingularization.FunctorialResolution.TowerAppend.isIso_restrict_of_disjoint_support (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isBlowupAlong_blowupProj R J V) U (fun x hx => hx)
  have hUs : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ⁻¹' (U : Set ((R.tower V).Y j)) = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ⁻¹' ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set _))ᶜ := rfl
  obtain ⟨_, _, _, hall⟩ := R.tower_admissible V
  have hC : ∀ n, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) n ∩ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ⁻¹' (U : Set ((R.tower V).Y j)) =
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ⁻¹' (R.tower V).B j n ∩ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ⁻¹' (U : Set ((R.tower V).Y j)) := by
    intro n
    rw [hUs]
    by_cases he : ∃ m, n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s j m
    · obtain ⟨m, rfl⟩ := he
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.colors_exceptionalIndex_eq_empty (R.tower_admissible V) j j m le_rfl, Set.preimage_empty, Set.empty_inter]
      exact Set.eq_empty_of_forall_notMem fun x hx => hx.2 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedColors_exceptionalIndex_subset h2 hOK V _ m hx.1)
    · push Not at he
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors_strictTransform R J V _ n he]
      exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.strictTransformSet_inter_compl _ _ _ ((hall j).2.2.2.2.2.2.2.1 n)
  have ht := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNormalCrossingsAt_transfer hGS (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) U _ _ hC (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) j) b hoff
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal, ← Scheme.IdealSheafData.comap_comp] at ht
  exact ht.2 hgood

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_towerNonNormalCrossingsLocus_iff (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).Y (j + 1)) :
    y ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V) (j + 1) ↔
      ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V)) (V.ideal.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j))
        ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (by omega : ¬ j + 1 ≤ j)).hom y) := by
  have hB : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B (j + 1) = fun n => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V)
      (by omega : ¬ j + 1 ≤ j)).hom ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V) n := funext fun n => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.colors_of_not_le V _ n
  have hI : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V) (j + 1) = (V.ideal.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j)).comap
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (by omega : ¬ j + 1 ≤ j)).hom := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le V (by omega : ¬ j + 1 ≤ j), Scheme.IdealSheafData.comap_comp]
  show ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt _ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).B (j + 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V) (j + 1)) y ↔ _
  rw [hB, hI, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNormalCrossingsAt_iso_iff hGS]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.unresolvedLocus_subset (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hOK : J.IsAdmissible)
    (h2 : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).comap (R.localStageToStage V ξ) = (J V ξ h).center)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hcl : IsClosed (R.unresolvedLocus V)) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).p (j + 1) '' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V) (j + 1) ⊆ R.unresolvedLocus V := by
  rintro _ ⟨y, hy, rfl⟩
  by_contra hx
  set b := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (by omega : ¬ j + 1 ≤ j)).hom y
  have hpx : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).p (j + 1) y = (R.tower V).p j (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V b) := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le V (by omega : ¬ j + 1 ≤ j)]; rfl
  rw [hpx] at hx
  have hoff : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V b ∉ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J V).support : Set ((R.tower V).Y j)) :=
    fun h => hx (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.stageCenter_support_subset R J hOK V hcl h)
  have hgood : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower V).Y j) ((R.tower V).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V b) := by
    by_contra hg
    exact hx ⟨_, hg, rfl⟩
  exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_towerNonNormalCrossingsLocus_iff R J hGS V y).1 hy (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isNormalCrossingsAt_off_center R J hGS hOK h2 V b hoff hgood)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isNormalCrossingsAt_over_generic (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u})
    (hL : ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (_ : R.IsGenericUnresolvedPoint V ξ) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V), (R.tower V).p j (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V b) = ξ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.extendedColors R J V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V)) (V.ideal.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ≫ (R.tower V).p j)) b)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ) :
    ξ ∉ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).p (j + 1) '' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V) (j + 1) := by
  rintro ⟨y, hy, hyξ⟩
  have hpx : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.extendedTower R J V).p (j + 1) y =
      (R.tower V).p j (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupProj R J V ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (T := R.tower V) (B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.blowupScheme R J V) (by omega : ¬ j + 1 ≤ j)).hom y)) := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.structureMap_of_not_le V (by omega : ¬ j + 1 ≤ j)]; rfl
  rw [hpx] at hyξ
  exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.mem_towerNonNormalCrossingsLocus_iff R J hGS V y).1 hy (hL V ξ h _ hyξ)

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.UnresolvedLocus
