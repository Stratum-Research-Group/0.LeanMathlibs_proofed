import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleInvarianceAtStages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationMap_comp_localizationToStage {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) {W Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W) (y : Y.X) (w : W.X)
    (ha : a.f y = w) : R.localSchemeMapOfEq a y w ha ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R Y y ≫ R.map a j := by
  subst ha
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localSchemeMapOfEq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localSchemeMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage]
  exact pullback.lift_fst _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.isEtaleInvariantAtStage_of_comap {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (K : ∀ Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, ((R.T Y).Y j).IdealSheafData)
    (hK : ∀ (W Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W), (K W).comap (R.map a j) = K Y) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleInvariantAtStage R W w (K W) := by
  intro Y y _ a b _ _ ha hb
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationMap_comp_localizationToStage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationMap_comp_localizationToStage,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hK, hK]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleInvarianceAtStages
