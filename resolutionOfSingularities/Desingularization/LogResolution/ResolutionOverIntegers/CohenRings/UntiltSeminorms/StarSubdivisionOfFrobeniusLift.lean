import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.StarBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision (HasToricLogCharts StarSubdivisionDescription)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
universe u

theorem starSubdivisionDescription_of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (hNF : NormalizationFinite Λ) (hL : LocalToricStructure Λ t) (T : EtaleChartStructure Λ) (hGC : HasToricLogCharts Λ t T)
    (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart Λ T) (hCC : LogChartComponentsAreFacets Λ T) (hCF : LogChartFaceIsUnitFace Λ T) (hLogChartMonomialBlowupChart : LogChartMonomialBlowupChart Λ T)
    (hCS : LogChartSaturatedBaseChange Λ T) : StarSubdivisionDescription Λ t :=
  starSubdivisionDescription_of_localToricStructure Λ t T (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) hL (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) hGC hCG hCC hCF hLogChartMonomialBlowupChart hCS

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder
