import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ConormalProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem isRegularRingOfSncChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : IsRegularRingOfSncChart Λ := by
  intro K _ _ _ A π hA hS
  obtain ⟨hN, -, -, -⟩ := NormalAffineChart.isNoetherianRing_and_isIntegrallyClosed_of_isNormalAffineChart hA
  refine isRegularRing_iff.2 fun p hp => ?_
  have hle : A ≤ localizationAt A p := NormalAffineChart.le_of_mem_spec ⟨p, hp, rfl⟩
  have hpt : IsChartPoint (localizationAt A p) := ⟨A, hA, p, hp, rfl⟩
  have hreg : IsRegularLocalRing (localizationAt A p) :=
    MonomialDegreeIdeal.isRegularLocalRingOfSnc Λ K π (localizationAt A p) hpt (hS _ ⟨p, hp, rfl⟩).1
  letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A p) p := NormalAffineChart.isLocalization_atPrime_localizationAt hp hle
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (localizationAt A p) (Localization.AtPrime p)).toRingEquiv

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
