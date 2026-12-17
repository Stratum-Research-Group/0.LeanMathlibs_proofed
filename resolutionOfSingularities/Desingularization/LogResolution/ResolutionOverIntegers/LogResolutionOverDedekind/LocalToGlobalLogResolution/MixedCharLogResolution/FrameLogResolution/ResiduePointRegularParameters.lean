import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceSncHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

namespace TraceLocalData

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

theorem isChartPoint_point : IsChartPoint d.R := by
  obtain ⟨chart, hA0, hRA0, -⟩ := exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) d.hRW
  exact ⟨chart, hA0, hRA0⟩

instance instIsLocalRingPoint : IsLocalRing d.R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isLocalRing_of_isChartPoint d.isChartPoint_point
instance instIsNoetherianRingPoint : IsNoetherianRing d.R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint d.isChartPoint_point

def regularParameters : Fin d.C.r ⊕ Fin d.C.c → d.R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators d.C d.boundaryEquation_mem

theorem coordinates_mem_maximalIdeal : ∀ j, d.regularParameters j ∈ maximalIdeal d.R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal d.C d.hS

theorem span_range_coordinates_eq_maximalIdeal : Ideal.span (Set.range d.regularParameters) = maximalIdeal d.R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.span_maximalIdealGenerators d.C d.hS

def residueRingHom : d.R →+* d.residuePoint := restrictResidueMap h.ρ d.hRO

theorem residueHom_surjective : Function.Surjective d.residueRingHom := restrictResidueMap_surjective h.ρ d.hRO

theorem ker_residueHom_eq_span : RingHom.ker d.residueRingHom = Ideal.span {d.regularParameters (Sum.inl d.i)} := ker_restrictResidueMap_eq_span h d.hRO d.C d.hS d.i d.hiff

theorem residueHom_boundaryEquation (l : Fin d.C.r) : ((d.residueRingHom (d.regularParameters (Sum.inl l)) : d.residuePoint) : h.KH) = d.residueBoundaryEquation l := rfl

theorem residueHom_parameter (j : Fin d.C.c) : ((d.residueRingHom (d.regularParameters (Sum.inr j)) : d.residuePoint) : h.KH) = d.residueParameter j := rfl

theorem isLocalRing_residuePoint : IsLocalSubalgebra d.residuePoint := ResidueMapLift.isLocalSubalgebra_residueSubalgebra h.res d.hRO (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap.isLocalSubalgebra_of_mem (isNormalVariety_modelSpace h) d.hRW)

instance instIsLocalRingResiduePoint : IsLocalRing d.residuePoint := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra d.isLocalRing_residuePoint

instance instIsNoetherianRingResiduePoint : IsNoetherianRing d.residuePoint := isNoetherianRing_of_surjective d.R d.residuePoint d.residueRingHom d.residueHom_surjective

theorem residueBoundaryEquation_ne_zero {l : Fin d.C.r} (hl : l ≠ d.i) : d.residueBoundaryEquation l ≠ 0 := by
  intro h0
  have hk : d.regularParameters (Sum.inl l) ∈ RingHom.ker d.residueRingHom := by
    rw [RingHom.mem_ker]; exact Subtype.ext h0
  rw [d.ker_residueHom_eq_span] at hk
  apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.notMem_span_image_comp_inl d.regularParameters d.coordinates_mem_maximalIdeal d.span_range_coordinates_eq_maximalIdeal d.C.dim (S := {d.i}) (i := l) (by simpa using hl)
  rwa [Set.image_singleton]

theorem maximalIdeal_residuePoint_eq_span_image : maximalIdeal d.residuePoint = Ideal.span (d.residueRingHom '' Set.range d.regularParameters) := by
  have : IsLocalHom d.residueRingHom := IsLocalHom.of_surjective _ d.residueHom_surjective
  rw [← Ideal.map_span, d.span_range_coordinates_eq_maximalIdeal, ← IsLocalRing.maximalIdeal_comap d.residueRingHom,
    Ideal.map_comap_of_surjective _ d.residueHom_surjective]

def maximalIdealGenerators : Set d.residuePoint :=
  Set.range (fun k => d.residueRingHom (d.regularParameters (Sum.inl (d.otherIndexEquiv k)))) ∪ Set.range (fun j => d.residueRingHom (d.regularParameters (Sum.inr j)))

theorem span_generators_eq_maximalIdeal : Ideal.span d.maximalIdealGenerators = maximalIdeal d.residuePoint := by
  rw [d.maximalIdeal_residuePoint_eq_span_image]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (⟨k, rfl⟩ | ⟨j, rfl⟩)
    · exact Ideal.subset_span ⟨_, ⟨Sum.inl (d.otherIndexEquiv k), rfl⟩, rfl⟩
    · exact Ideal.subset_span ⟨_, ⟨Sum.inr j, rfl⟩, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨l | j, rfl⟩, rfl⟩
    · by_cases hl : l = d.i
      · subst hl
        have : d.residueRingHom (d.regularParameters (Sum.inl d.i)) = 0 := by
          rw [← RingHom.mem_ker, d.ker_residueHom_eq_span]; exact Ideal.mem_span_singleton_self _
        rw [SetLike.mem_coe, this]; exact zero_mem _
      · refine Ideal.subset_span (Or.inl ⟨d.otherIndexEquiv.symm ⟨l, hl⟩, ?_⟩)
        simp
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)

theorem val_image_generators : Subtype.val '' d.maximalIdealGenerators = Set.range d.residueOtherBoundaryEquation ∪ Set.range d.residueParameter := by
  rw [maximalIdealGenerators, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

theorem nonUnitsIn_residuePoint_eq_spanIn : nonUnitsIn d.residuePoint = spanIn d.residuePoint (Set.range d.residueOtherBoundaryEquation ∪ Set.range d.residueParameter) := by
  rw [← d.val_image_generators]
  ext z
  constructor
  · rintro ⟨hz, hnu⟩
    have : (⟨z, hz⟩ : d.residuePoint) ∈ maximalIdeal d.residuePoint := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff]; exact hnu
    rw [← d.span_generators_eq_maximalIdeal] at this
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_mem_spanIn_iff d.maximalIdealGenerators ⟨z, hz⟩).2 this
  · intro hz
    have hzS : z ∈ d.residuePoint := spanIn_subset (by rintro _ ⟨w, -, rfl⟩; exact w.2) hz
    have hm := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_mem_spanIn_iff d.maximalIdealGenerators ⟨z, hzS⟩).1 hz
    rw [d.span_generators_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff] at hm
    exact ⟨hzS, hm⟩

end TraceLocalData

namespace TraceLocalData

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

theorem krullDim_residuePoint_le : ringKrullDim d.residuePoint ≤ ((d.C.r - 1 + d.C.c : ℕ) : WithBot ℕ∞) := by
  refine (ringKrullDim_le_spanFinrank_maximalIdeal d.residuePoint).trans ?_
  have hle : (maximalIdeal d.residuePoint).spanFinrank ≤ d.C.r - 1 + d.C.c := by
    rw [← d.span_generators_eq_maximalIdeal]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_range _).union (Set.finite_range _))).trans ?_
    refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
    · rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
  exact_mod_cast hle

theorem le_krullDim_residuePoint : ((d.C.r - 1 + d.C.c : ℕ) : WithBot ℕ∞) ≤ ringKrullDim d.residuePoint := by
  apply Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.natCast_le_of_add_le_add_right (d.C.r - 1 + d.C.c) 1
  have hr : 1 + (d.C.r - 1 + d.C.c) = d.C.r + d.C.c := by have := d.i.2; omega
  rw [hr, ← d.C.dim, ← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective d.residueHom_surjective), d.ker_residueHom_eq_span]
  have hj : (({d.regularParameters (Sum.inl d.i)} : Finset d.R) : Set d.R) ⊆ Ring.jacobson d.R := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    intro z hz
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
    rw [hz]; exact d.coordinates_mem_maximalIdeal _
  have := ringKrullDim_le_ringKrullDim_quotient_add_card {d.regularParameters (Sum.inl d.i)} hj
  rw [Finset.coe_singleton, Finset.card_singleton] at this
  exact_mod_cast this

end TraceLocalData

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem residueParametersGenerate : ResidueParametersGenerate.{u} p := by
  intro K _ _ _ h _ d _ _
  exact ⟨fun k => d.residueBoundaryEquation_ne_zero (d.otherIndexEquiv k).2, d.nonUnitsIn_residuePoint_eq_spanIn, le_antisymm d.krullDim_residuePoint_le d.le_krullDim_residuePoint⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

end
