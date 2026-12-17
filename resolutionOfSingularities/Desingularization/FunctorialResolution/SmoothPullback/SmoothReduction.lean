import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
namespace Desingularization.FunctorialResolution.SmoothPullback.SmoothReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SmoothPullback.comap_reducedIdeal_of_smooth {W V : Scheme.{u}} (f : V ⟶ W) [Smooth f] (Z : Set W) :
    (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal Z).comap f = _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (f.base ⁻¹' Z) := by
  have hr : IsReduced (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal Z).subscheme :=
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal W _
  have : Smooth (pullback.snd f (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal Z).subschemeι) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback f (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal Z).subschemeι) ‹Smooth f›
  have : IsReduced (pullback f (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal Z).subschemeι) :=
    _root_.Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.reduced_of_smooth_over_reduced _ _ (pullback.snd f (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal Z).subschemeι)
  have hrad : ((_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal Z).comap f).radical = (_root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal Z).comap f :=
    _root_.AlgebraicGeometry.Scheme.Hom.radical_ker _
  rw [← hrad, ← Scheme.IdealSheafData.vanishingIdeal_support, _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal]
  congr 1
  ext x
  simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
    Set.mem_preimage]
  rw [← Set.mem_preimage, f.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]

end

end Desingularization.FunctorialResolution.SmoothPullback.SmoothReduction
