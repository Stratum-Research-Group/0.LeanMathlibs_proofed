import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructureOfToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogBlowupPointLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

theorem localToricStructure_of_frobeniusLiftBase (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {ee mt : ℕ} (sb : Fin ee → Λ) (t : Fin mt → Λ) (ph : Λ →+* Λ) (hW : FrobeniusLiftBase Λ p κ red sb t ph)
    (hB : ChartAxioms Λ) (hVr : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hK : KrullDomainProperty Λ) (hN : NormalizedBlowupProperties Λ)
    (hE : ExistsToricChartOfPrincipal Λ) (hG : ToricChartIsLogRegular Λ) (hM : ToricChartMonomialProperties Λ) (hToricBaseChange : ToricChartBaseChange Λ) : LocalToricStructure Λ t := by
  have h1 := ChartAxioms.existsToricChartAtPointOfChartAxioms Λ p κ red ee mt sb t ph hW hB hE hG
  have h2 := ChartAxioms.existsFacePrimeOfChartAxioms Λ p κ red ee mt sb t ph hW hB hE hM
  have h3 := ChartAxioms.isLogRegular_logBlowupPoint_of_goodChart Λ p κ red ee mt sb t ph hW hB hE hG hToricBaseChange
  exact localToricStructure_of_existsToricChartAtPoint Λ t hB hVr hI hK hN h1 h2 h3

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
