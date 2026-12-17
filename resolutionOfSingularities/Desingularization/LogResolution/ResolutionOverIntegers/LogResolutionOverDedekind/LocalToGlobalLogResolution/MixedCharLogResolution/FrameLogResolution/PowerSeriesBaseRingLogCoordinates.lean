import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryIdealNonUnitsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartLogCoordinatesAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PowerSeriesBaseRingFreeQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PreimageResidueSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ExtensionByIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

theorem faceLogCoordinatesWithDivisorsAbove_of_quotientByFaceIsFree (k : Type u) [CommRing k] [IsNoetherianRing k] (hQ : ToricChartComponents.QuotientByFaceIsFree k)
    (hP : FaceBasisMonomialsPrime k) : FaceLogCoordinatesWithDivisorsAbove k := by
  intro K _ _ _ π m D V A p r Q e α β hp hnu hV hAV T hBd hU hDl R hR hαR hCS u hu hRu hαu
  obtain ⟨C, hCQ, t, φ, ht, hφ, hφu, hδ, hdec, hCe⟩ :=
    faceLogCoordinatesAbove_of_quotientByFaceIsFree k hQ hP K π D V A p Q e α β hp hnu hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
  have hpt : IsChartPoint u := (ToricChartComponents.isChartPoint_and_exists_eq_div_of_isNormalVariety hV (hAV hu)).1
  obtain ⟨hB, hA⟩ := boundaryEquation_mem_nonUnitsIn_of_divisor hpt C hCQ hαu (hBd u hu).1 hDl
  have hE : ∀ i, unitMonomial e (t i) = ((C.e i : K) / unitMonomial e (t i))⁻¹ * C.boundaryEquation i := fun i => by
    have h0 : unitMonomial e (t i) ≠ 0 := Units.ne_zero _
    have h1 : (C.e i : K) ≠ 0 := Units.ne_zero _
    unfold LogCoordinates.boundaryEquation
    field_simp
  refine ⟨C, hCQ, t, φ, ht, hφ, hφu, hδ, hdec, hCe, fun i => ?_, fun j O hO huO => ?_⟩
  · obtain ⟨j, O, hO, huO, hn, hu'⟩ := hA i
    refine ⟨j, O, hO, huO, ?_, fun i' hi' => ?_⟩
    · rw [hE i]; exact mul_mem_nonUnitsIn (huO (isUnitIn_inv (hCe i)).1) hn
    · rw [hE i']; exact isUnitIn_mul (isUnitIn_of_le huO (isUnitIn_inv (hCe i'))) (hu' i' hi')
  · obtain ⟨i, hi⟩ := hB j O hO huO
    exact ⟨i, by rw [hE i]; exact mul_mem_nonUnitsIn (huO (isUnitIn_inv (hCe i)).1) hi⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceQuotientFreeness Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem chartLogCoordinatesAtGeneralizations_powerSeriesBaseRing (hP : FaceBasisMonomialsPrime (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) : ChartLogCoordinates.ChartLogCoordinatesAtGeneralizations.{u} p := by
  intro K _ _ _ F nD D V h A r Q e α β _ hAV T hb R hR hαR hCS u hu hRu hαu
  haveI := isNoetherianRing_powerSeriesBaseRing.{u} p
  have hV := h.2.2.1
  have hU : ∀ R0 ∈ spec A, IsUnitIn R0 (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R0 := fun R0 hR0 hu0 =>
    DualMonomials.isSncWithDivisors_of_one_mem_pullback h (hAV hR0) (by
      rw [(hb R0 hR0).1]
      exact mem_spanIn_singleton_iff.2 ⟨(unitMonomial e α)⁻¹, hu0.2.2, by rw [inv_mul_cancel₀ hu0.2.1]⟩)
  have hDl : ∀ j, ∀ O ∈ D j, IsLocalSubalgebra O := fun j O hO => ResidueMapLift.isLocalSubalgebra_of_isValuationSubalgebra ((h.2.1.1 j).2 O hO).2.1.1
  exact faceLogCoordinatesWithDivisorsAbove_of_quotientByFaceIsFree _ (quotientByFaceIsFree_powerSeriesBaseRing_of_hasToricAdicChartProperties p) hP K (pullback F.X F.π) D V A p Q e α β Fact.out
    (MonomialIntegralClosure.not_isUnit_natCast_residueChar p) hV hAV T hb hU hDl R hR hαR hCS u hu hRu hαu

theorem chartPrimeMonomialsCutBoundary_powerSeriesBaseRing (hP : FaceBasisMonomialsPrime (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) : DualMonomials.ChartPrimeMonomialsCutBoundary (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) :=
  haveI := isNoetherianRing_powerSeriesBaseRing.{u} p
  chartPrimeMonomialsCutBoundary_of_faceLogCoordinatesAbove _ (faceLogCoordinatesAbove_of_quotientByFaceIsFree _ (quotientByFaceIsFree_powerSeriesBaseRing_of_hasToricAdicChartProperties p) hP)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
