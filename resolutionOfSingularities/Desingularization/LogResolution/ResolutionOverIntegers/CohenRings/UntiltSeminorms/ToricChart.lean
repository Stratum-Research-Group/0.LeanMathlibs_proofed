import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructureOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivisionOfToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem localToricStructure_of_toricChart (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular Λ)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties Λ) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LocalToricStructure Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.localToricStructure_of_frobeniusLiftBase Λ p κ red s t φ hB (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB)
    (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB)) hE hG hM hToricBaseChange

theorem toricPrincipalizationOfGoodOverBase_of_toricChart (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular Λ)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties Λ) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange Λ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivisionOfLocalToricStructure.toricPrincipalizationOfGoodOverBase_of_localToricStructure hB (localToricStructure_of_toricChart hB hE hG hM hToricBaseChange) hM hG hToricBaseChange hE hC

theorem blowupFoundationsAndToricResolution_of_toricChart (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular Λ)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties Λ) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange Λ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivisionOfLocalToricStructure.blowupFoundationsAndToricResolution_of_localToricStructure hB (localToricStructure_of_toricChart hB hE hG hM hToricBaseChange) hM hG hToricBaseChange hE hC
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivisionOfToricChart
