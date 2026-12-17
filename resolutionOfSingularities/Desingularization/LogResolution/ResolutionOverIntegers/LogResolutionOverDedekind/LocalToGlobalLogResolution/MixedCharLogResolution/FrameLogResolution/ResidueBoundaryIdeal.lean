import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RadicalBoundaryProduct
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

theorem mem_of_not_isUnit_localizationAt {k L : Type u} [CommRing k] [Field L] [Algebra k L] {S : Subalgebra k L} (P : Ideal S)
    {b : S} (hb : ¬ IsUnitIn (localizationAt S P) (b : L)) : b ∈ P := by
  by_contra hP
  apply hb
  have h0 : (b : L) ≠ 0 := fun h0 => hP (by rw [show b = 0 from Subtype.ext h0]; exact zero_mem P)
  exact ⟨Algebra.subset_adjoin (Or.inl b.2), h0, Algebra.subset_adjoin (Or.inr ⟨b, hP, rfl⟩)⟩

namespace TraceLocalData

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

def residueEquationIdeal (l : Fin d.C.r) : Ideal d.residuePoint := Ideal.span {d.residueRingHom (d.regularParameters (Sum.inl l))}

theorem comap_residueBoundaryIdeal (l : Fin d.C.r) :
    (d.residueEquationIdeal l).comap d.residueRingHom = Ideal.span ((fun j => d.regularParameters (Sum.inl j)) '' {d.i, l}) := by
  have e : d.residueEquationIdeal l = Ideal.map d.residueRingHom (Ideal.span {d.regularParameters (Sum.inl l)}) := by
    rw [residueEquationIdeal, Ideal.map_span, Set.image_singleton]
  rw [e, Ideal.comap_map_of_surjective _ d.residueHom_surjective, ← RingHom.ker_eq_comap_bot, d.ker_residueHom_eq_span, Set.image_pair,
    Ideal.span_insert, sup_comm]

theorem residueBoundaryIdeal_isPrime (l : Fin d.C.r) : (d.residueEquationIdeal l).IsPrime := by
  have hP := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isPrime_span_image_comp_inl d.regularParameters d.coordinates_mem_maximalIdeal d.span_range_coordinates_eq_maximalIdeal d.C.dim {d.i, l}
  rw [← d.comap_residueBoundaryIdeal l] at hP
  have e : d.residueEquationIdeal l = Ideal.map d.residueRingHom ((d.residueEquationIdeal l).comap d.residueRingHom) := (Ideal.map_comap_of_surjective _ d.residueHom_surjective _).symm
  rw [e]
  exact Ideal.map_isPrime_of_surjective d.residueHom_surjective (by rw [RingHom.ker_eq_comap_bot]; exact Ideal.comap_mono bot_le)

theorem tracePrime_eq_residueBoundaryIdeal {O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {l : Fin d.C.r}
    (hiffl : ∀ z ∈ d.R, z ∈ nonUnitsIn O' ↔ z ∈ spanIn d.R {d.C.boundaryEquation l}) : d.tracePrime O' = d.residueEquationIdeal l := by
  apply le_antisymm
  · rw [tracePrime, Ideal.span_le]
    rintro z ⟨x, hxR, hxO', hz⟩
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 ((hiffl _ hxR).1 hxO')
    refine Ideal.mem_span_singleton'.2 ⟨d.residueRingHom ⟨r, hr⟩, Subtype.ext ?_⟩
    rw [← hz, show x = ⟨r, d.hRO hr⟩ * ⟨d.C.boundaryEquation l, d.hRO (d.boundaryEquation_mem l)⟩ from Subtype.ext e, map_mul]
    rfl
  · rw [residueEquationIdeal, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨⟨d.C.boundaryEquation l, d.hRO (d.boundaryEquation_mem l)⟩, d.boundaryEquation_mem l, (hiffl _ (d.boundaryEquation_mem l)).2 (Submodule.subset_span rfl), rfl⟩

end TraceLocalData

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

end
