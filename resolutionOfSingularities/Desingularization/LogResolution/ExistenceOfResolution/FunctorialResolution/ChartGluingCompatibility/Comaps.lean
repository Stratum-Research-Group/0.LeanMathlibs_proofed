import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OpenImmersionComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.OverlapCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.Comaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isColoredSncScheme_comap_etale {V Y : Scheme.{u}} {s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))} {π : V.IdealSheafData}
    {ι : Type} {B : ι → Set V} (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B) (f : Y ⟶ V) [Etale f] [IsSeparated f] [QuasiCompact f] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p (f ≫ s) (π.comap f) (fun n => f ⁻¹' B n) := by
  obtain ⟨h1, h2, h3, h4, hreg, hp, hnd, hfin, hcl, hun, hgood⟩ := hV
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun y => ?_,
    fun U => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.natCast_mem_comap f p hp U, ?_, ?_, fun n => (hcl n).preimage f.continuous, ?_,
    fun y hy => ?_⟩
  · have := hreg (f y)
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_stalk_of_etale f y).1
  · rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap f.continuous f.isOpenMap π.support.isClosed hnd
  · exact hfin.subset (fun n ⟨y, hy⟩ => ⟨f y, hy⟩)
  · rw [← Set.preimage_iUnion, hun, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage]
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNormalCrossingsAt_comap f B π y (hgood _ (_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp hy))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isIntegrallyClosedIdealSheaf_comap_openImmersion {X Y : Scheme.{u}} {K : Y.IdealSheafData} (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf K) (f : X ⟶ Y)
    [IsOpenImmersion f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf (K.comap f) := by
  intro U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingIdealSheaves.integrallyClosedIdeal_comap _ (hK _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.Comaps
