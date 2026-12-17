import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpread
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatSpreadOfLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.GaussNormSupermultiplicativity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

theorem existsToricChartOfPrincipal {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] : ExistsToricChartOfPrincipal Λ :=
  existsToricChartOfPrincipal_of_flatSpread (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogCoordinateNeighborhood.logRegularFlatSpread Λ)

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsBasicOpenIsSncAt (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    ExistsBasicOpenIsSncAt Λ t :=
  existsBasicOpenIsSncAt_of_flatSpread hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogCoordinateNeighborhood.logRegularFlatSpread Λ)

theorem sncLocusOpen (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    SncLocusOpen Λ t :=
  LogResolutionFromFiniteNormalization.sncLocusOpen_of_normalizationFinite (StarSubdivisionOfLocalToricStructure.normalizationFinite_of_frobeniusLiftBase hB) hB (existsBasicOpenIsSncAt hB)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
