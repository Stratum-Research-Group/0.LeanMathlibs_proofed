import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.DisjointUnionSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.QuasiProjectiveCoproducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.SmoothAndEtaleAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.NormalOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductComaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.app_top_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.comap_coprod_desc_comap_inl {X Y Z : Scheme.{u}} (I : Z.IdealSheafData) (f : X ⟶ Z) (g : Y ⟶ Z) :
    (I.comap (coprod.desc f g)).comap coprod.inl = I.comap f := by
  rw [← Scheme.IdealSheafData.comap_comp, coprod.inl_desc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.comap_coprod_desc_comap_inr {X Y Z : Scheme.{u}} (I : Z.IdealSheafData) (f : X ⟶ Z) (g : Y ⟶ Z) :
    (I.comap (coprod.desc f g)).comap coprod.inr = I.comap g := by
  rw [← Scheme.IdealSheafData.comap_comp, coprod.inr_desc]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductComaps
