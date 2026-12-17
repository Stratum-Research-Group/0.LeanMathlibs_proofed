import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LogPrincipalizationStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SncStructureOfHyperplaneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.QuasiProjectiveStructureNearPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsSncStructureNearOfHyperplaneIdeal_of_logPrincipalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.{u} Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsSncStructureNearOfHyperplaneIdeal Λ p κ red s t φ := fun hB =>
  existsSncStructureNearOfHyperplaneIdeal_of_idealSheafProperties Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) hI
    (hasStructureNearPointsWithIdealNormPos_of_logPrincipalization Λ p κ red s t φ hFN hE) hB

theorem existsSncStructureNearOfHyperplaneIdealWith_of_logPrincipalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hI : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.{u} Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsSncStructureNearOfHyperplaneIdealWith Λ p κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.existsSncStructureNearOfHyperplaneIdealWith_of_hyperplaneIdeal Λ p κ red s t φ (existsSncStructureNearOfHyperplaneIdeal_of_logPrincipalization Λ p κ red s t φ hFN hI hE)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
