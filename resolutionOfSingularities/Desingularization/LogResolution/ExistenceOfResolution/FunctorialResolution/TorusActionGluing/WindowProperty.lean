import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.FlatChartRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.RegularityUnderSmoothMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ActionsFromLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.NormalCrossingsUnderSmoothMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.WindowProperty
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {s : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.pullback_along_smooth_affine (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {Y : Scheme.{u}} (f : Y ⟶ X.V) [Smooth f] [IsAffineHom f] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p (f ≫ X.str) (X.π.comap f) (fun n => f ⁻¹' X.B n) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData X
  obtain ⟨h1, h2, h3, h4, hreg, hp, hnd, hfin, hcl, hun, hgood⟩ := X.crs
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun y => ?_,
    fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.natCast_mem_comap f p hp V, ?_, ?_, fun n => (hcl n).preimage f.continuous, ?_,
    fun y hy => ?_⟩
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isRegularLocalRing_stalk_iff_of_smooth f y).2 (hreg _)
  · rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap f.continuous f.isOpenMap X.π.support.isClosed hnd
  · exact hfin.subset (fun n ⟨y, hy⟩ => ⟨f y, hy⟩)
  · rw [← Set.preimage_iUnion, hun, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage]
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNormalCrossingsAt_comap_of_smooth X.V Y f inferInstance X.B X.π y
      (hgood _ (_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp hy))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.smoothPullbackDatum (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {Y : Scheme.{u}} (f : Y ⟶ X.V) [Smooth f] [IsAffineHom f] (n : ℕ)
    (hdim : ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) ≤ n) (hr : 2 * n + 1 ≤ X.r0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s where
  V := Y
  str := f ≫ X.str
  π := X.π.comap f
  B := fun m => f ⁻¹' X.B m
  crs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.pullback_along_smooth_affine X f
  Tm := X.Tm.comap f
  Tm_inv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isLocallyPrincipalNonZeroDivisor_comap f X.Tm_inv
  r0 := X.r0
  Tm_pow := fun U => by
    have hT : X.Tm ^ X.r0 = X.π := Scheme.IdealSheafData.ext (funext fun U => by
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, X.Tm_pow U])
    rw [← hT, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  n := n
  dim_le := hdim
  r0_ge := hr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.windowProperty_of_actionExists (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionExistsForCoactions.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ExistsTorusActionOnWindow.{u} p := by
  intro s0 X0 c hc hw hroom
  obtain ⟨n, hn, hr⟩ := hroom
  obtain ⟨W, pr, act, τ, hA⟩ := hG X0.V c hc
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData X0
  have hsp : Smooth pr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_smooth hc hA
  have hsa : Smooth act := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.action_smooth hc hA
  have hap : IsAffineHom pr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_isAffineHom hc hA
  obtain ⟨hπ, hT, hB⟩ := hw
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.smoothPullbackDatum X0 pr (n + 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.stalk_ringKrullDim_le_succ hc hA n hn) hr, pr, act, τ, hA, ⟨⟨hsp, rfl, fun m => rfl⟩, rfl, rfl, rfl⟩,
    ⟨⟨hsa, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_action_eq_comap_projection hc hA _ hπ).symm, fun m => ?_⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_action_eq_comap_projection hc hA _ hT).symm, rfl,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.hom_spec_localization_ext _ _⟩, fun I hI => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_action_eq_comap_projection hc hA I hI⟩
  obtain ⟨Im, hIm, hs⟩ := hB m
  show pr ⁻¹' X0.B m = act ⁻¹' X0.B m
  rw [← hs]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.action_preimage_support_eq hc hA Im hIm).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.WindowProperty
