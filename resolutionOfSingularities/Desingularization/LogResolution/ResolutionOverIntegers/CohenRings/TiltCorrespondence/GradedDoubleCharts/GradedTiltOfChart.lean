import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedTiltOfComponentData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.HomogeneousSingularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.SimpleNormalCrossingsAlongBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.QuotientResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.FrameOfGradedSncDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

universe u

variable {p : ℕ} [Fact p.Prime]

theorem existsGradedTiltOfChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u}
    [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ExistsGradedTiltOfChart Λ hB :=
  existsGradedTiltOfChart_of_existsHomogeneousSingularLocusIdeal Λ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.existsHomogeneousSingularLocusIdeal p κ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.OpenRegularLocus.finite_frobenius_of_frobeniusLiftBase hB)) (existsGradedTiltOfComponentData Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.sncAlongOfBoundarySnc (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.isRegularLocalRingOfSnc Λ hB))
    (fun kb _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsFrameOfGradedSncDomain kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
