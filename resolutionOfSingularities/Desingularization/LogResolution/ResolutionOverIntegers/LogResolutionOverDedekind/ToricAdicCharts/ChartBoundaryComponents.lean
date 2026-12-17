import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.UnitLocusRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ComponentsFacetsCondition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.UnitLocusPoints

theorem chartBoundaryComponentsFacets_of_unitLocusPointsRegular (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hC : ComponentsEqFacets Λ) (hPU : UnitLocusPointsRegular Λ) :
    ChartBoundaryComponentsFacets Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ π m D V A r Q e α β hp hV hAV T hBd hU R hR hαR hCS
  obtain ⟨h1, h2⟩ := hC p κ red ee m₀ sb t ph hB K π D V A Q e α β hp hV hAV T hBd hU R hR hαR hCS
  exact ⟨h1, h2, hPU p κ red ee m₀ sb t ph hB K π D V A Q e α β hp hV hAV T hBd hU R hR hαR hCS⟩

theorem chartBoundaryComponentsFacets_of_primeMonomials (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hC : ComponentsEqFacets Λ) (hQ : QuotientByUnitFaceFree Λ)
    (hP : PrimeMonomialsAtUnitLocus Λ) : ChartBoundaryComponentsFacets Λ :=
  chartBoundaryComponentsFacets_of_unitLocusPointsRegular Λ hC (unitLocusPointsRegular_of_quotientByUnitFaceFree Λ hQ hP)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.UnitLocusPoints
