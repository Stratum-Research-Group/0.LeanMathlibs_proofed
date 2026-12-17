import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {s : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isColoredSncScheme_comap (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {Y : Scheme.{u}} (f : Y ⟶ X.V) [Etale f] [IsSeparated f]
    [QuasiCompact f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p (f ≫ X.str) (X.π.comap f) (fun n => f ⁻¹' X.B n) := by
  obtain ⟨h1, h2, h3, h4, hreg, hp, hnd, hfin, hcl, hun, hgood⟩ := X.crs
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun y => ?_,
    fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.natCast_mem_comap f p hp V, ?_, ?_, fun n => (hcl n).preimage f.continuous, ?_,
    fun y hy => ?_⟩
  · have := hreg (f y)
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_stalk_of_etale f y).1
  · rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap f.continuous f.isOpenMap X.π.support.isClosed hnd
  · exact hfin.subset (fun n ⟨y, hy⟩ => ⟨f y, hy⟩)
  · rw [← Set.preimage_iUnion, hun, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage]
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNormalCrossingsAt_comap f X.B X.π y (hgood _ (_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp hy))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {Y : Scheme.{u}} (f : Y ⟶ X.V) [Etale f] [IsSeparated f]
    [QuasiCompact f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s where
  V := Y
  str := f ≫ X.str
  π := X.π.comap f
  B := fun n => f ⁻¹' X.B n
  crs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isColoredSncScheme_comap X f
  Tm := X.Tm.comap f
  Tm_inv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isLocallyPrincipalNonZeroDivisor_comap f X.Tm_inv
  r0 := X.r0
  Tm_pow := fun U => by
    have hT : X.Tm ^ X.r0 = X.π := Scheme.IdealSheafData.ext (funext fun U => by
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, X.Tm_pow U])
    rw [← hT, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  n := X.n
  dim_le := fun y => by
    have := X.crs.2.2.2.2.1 (f y)
    rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isRegularLocalRing_stalk_of_etale f y).2.1]
    exact X.dim_le _
  r0_ge := X.r0_ge

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_data_of_etale (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowDataOfEtale.{u} p := by
  intro s X Y f hE hS hQ
  have hsm : Smooth f := inferInstance
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback X f) f := ⟨⟨hsm, rfl, fun n => rfl⟩, rfl, rfl, rfl⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback X f, Iso.refl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback X f).V, ?_⟩
  have e : ((Iso.refl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback X f).V).hom ≫ f : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback X f).V ⟶ X.V) =
      (f : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback X f).V ⟶ X.V) := Category.id_comp f
  exact (congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback X f)) e).mpr key

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
