import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank.SmoothMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.FlatRegularFibers
open IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.not_mem_maximalIdeal_sq_of_flat_regular_fiber {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [Algebra A B] [IsRegularLocalRing A] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hF : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)))
    {t : A} (ht : t ∈ maximalIdeal A) (ht2 : t ∉ maximalIdeal A ^ 2) :
    algebraMap A B t ∉ maximalIdeal B ^ 2 := by
  have hB : IsRegularLocalRing B := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularIffOfFlatRegularClosedFiber A B hF).mp inferInstance
  set I : Ideal A := Ideal.span {t} with hI
  have hA' : IsRegularLocalRing (A ⧸ I) := _root_.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton ht ht2
  set J : Ideal B := I.map (algebraMap A B) with hJ
  have hIm : J = Ideal.span {algebraMap A B t} := by
    rw [hJ, hI, Ideal.map_span, Set.image_singleton]
  have htB : algebraMap A B t ∈ maximalIdeal B := map_nonunit (algebraMap A B) t ht
  have hne : J ≠ ⊤ := by
    rw [hIm, Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal _).mp htB
  have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (B ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : Module.Flat (A ⧸ I) (B ⧸ J) :=
    Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv
  have : IsLocalHom (algebraMap (A ⧸ I) (B ⧸ J)) := by
    constructor
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : IsUnit (Ideal.Quotient.mk J (algebraMap A B a)) := hx
    have h2 : IsUnit (algebraMap A B a) := IsLocalHom.map_nonunit _ h1
    exact (IsLocalHom.map_nonunit _ h2).map _
  have hmA : maximalIdeal (A ⧸ I) = (maximalIdeal A).map (Ideal.Quotient.mk I) :=
    (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hfib : (maximalIdeal (A ⧸ I)).map (algebraMap (A ⧸ I) (B ⧸ J)) =
      ((maximalIdeal A).map (algebraMap A B)).map (Ideal.Quotient.mk J) := by
    rw [hmA, Ideal.map_map, Ideal.map_map]
    rfl
  have hsup : J ⊔ (maximalIdeal A).map (algebraMap A B) = (maximalIdeal A).map (algebraMap A B) := by
    refine sup_eq_right.mpr (Ideal.map_mono ?_)
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact ht
  have hF' : IsRegularLocalRing ((B ⧸ J) ⧸ (maximalIdeal (A ⧸ I)).map (algebraMap (A ⧸ I) (B ⧸ J))) := by
    rw [hfib]
    let e := (DoubleQuot.quotQuotEquivQuotSup J ((maximalIdeal A).map (algebraMap A B))).trans
      (Ideal.quotEquivOfEq hsup)
    exact IsRegularLocalRing.of_ringEquiv e.symm
  have hB' : IsRegularLocalRing (B ⧸ J) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularIffOfFlatRegularClosedFiber (A ⧸ I) (B ⧸ J) hF').mp hA'
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht2 (Ideal.zero_mem _)
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.not_mem_maximalIdeal_sq_of_ker_le_span (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    (fun h => ht0 (hinj (by rw [h, map_zero]))) ?_ ?_
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hIm]; exact Ideal.mem_span_singleton_self _)
  · rw [Ideal.mk_ker, hIm]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.FlatRegularFibers
