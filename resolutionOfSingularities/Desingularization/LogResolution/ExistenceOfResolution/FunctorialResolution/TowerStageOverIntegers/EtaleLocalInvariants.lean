import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleInvarianceAtStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleLocalInvariants
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.etale_towerMap {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) {W Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W) (hc : Etale c.f) :
    Etale (R.map c j) :=
  MorphismProperty.of_isPullback (P := @Etale) ((Classical.choose_spec (R.func W Y c) j).1.flip) hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.etaleLocalInvariant_of_etaleInvariant : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.EtaleLocalInvariantOfEtaleInvariant.{u} := by
  intro hI0 j R W w XX q Jf hG Y y _ a b ha hb _ _ θ hθ _
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.etale_towerMap R a ha
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.etale_towerMap R b hb
  have hA : Etale (pullback.fst q (R.map a j)) := inferInstance
  have hB : Etale (θ ≫ pullback.fst q (R.map b j)) := by
    have : Etale (pullback.fst q (R.map b j)) := inferInstance
    exact inferInstance
  have heq : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).comap (pullback.fst q (R.map a j)) =
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).comap (θ ≫ pullback.fst q (R.map b j)) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
      pullback.condition, pullback.condition, ← Category.assoc, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, hI0, hI0, hθ]
  have h := hG _ _ _ hA hB heq
  refine ⟨⊤, trivial, fun U _ => ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.comap_eq_top_of_disjoint_support {X Y : Scheme.{u}} (J : X.IdealSheafData) (f : Y ⟶ X)
    (h : ∀ y, f y ∉ (J.support : Set X)) : J.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff (J.comap f)).1
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  simpa using h x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleLocalInvariants
