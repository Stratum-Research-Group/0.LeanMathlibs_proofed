import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.SmoothCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.NormalCrossingsUnderSmoothMaps
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothLocusRegularStalk
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCharts.SmoothProjection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCharts.smooth_projection {X : Scheme.{u}} (U : X.affineOpens) : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) := by
  have hC : Smooth (Spec.map (CommRingCat.ofHom
      (LaurentPolynomial.C : Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)))) :=
    HasRingHomProperty.Spec_iff.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.smooth_laurentPolynomial_C _)
  have hOI : IsOpenImmersion (IsAffineOpen.fromSpec (X := X) (U := U.1) U.2) :=
    IsAffineOpen.isOpenImmersion_fromSpec (hU := U.2)
  have hF : Smooth (IsAffineOpen.fromSpec (X := X) (U := U.1) U.2) := inferInstance
  exact MorphismProperty.comp_mem @Smooth _ _ hC hF

variable {p : ℕ} [Fact p.Prime]

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCharts.multiplicative_group_chart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ProductWithMultiplicativeGroupPreservesSetup.{u} p := by
  intro s X U
  have hsm : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCharts.smooth_projection U
  obtain ⟨h1, h2, h3, h4, hreg, hp, hnd, hfin, hcl, hun, hgood⟩ := X.crs
  have : IsAffine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver U) := inferInstance
  refine ⟨?_, inferInstance, ?_, inferInstance, fun y => ?_,
    fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.natCast_mem_comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) p hp V, ?_, ?_,
    fun n => (hcl n).preimage (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U).continuous, ?_, fun y hy => ?_⟩
  · infer_instance
  · exact (HasAffineProperty.iff_of_isAffine (P := @AlgebraicGeometry.QuasiCompact)
      (Q := fun X _ _ _ ↦ CompactSpace X)).mpr (show CompactSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver U) by infer_instance)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_stalk_of_mem_smoothLocus (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) y (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial) (hreg _)
  · rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNowhereDense_preimage_of_isOpenMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U).continuous (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U).isOpenMap
      X.π.support.isClosed hnd
  · exact hfin.subset (fun n ⟨y, hy⟩ => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U y, hy⟩)
  · rw [← Set.preimage_iUnion, hun, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage]
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNormalCrossingsAt_comap_of_smooth _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) hsm X.B X.π y
      (hgood _ (_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp hy))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCharts.SmoothProjection
