import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ConnectedBoundaryWindowConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ComponentDecompositionOfGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsBoundaryComponentDecomposition (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsBoundaryComponentDecomposition Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.existsBoundaryComponentDecomposition_of_gradingProperties (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (gradingProperties_of_frobeniusLiftBase hB)

theorem windowConditionsOfConnectedBoundary (hNF : NormalizationFinite Λ) (hBall : BallRestrictsToOpenOfBase Λ p κ red s t φ) :
    WindowConditionsOfConnectedBoundaryOverBase Λ p κ red s t φ := fun hB =>
  windowConditionsOfConnectedBoundary_of_chartAxioms Λ p κ red s t φ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (valuativePointProperties_of_frobeniusLiftBase hB)
    (modelProperties_of_frobeniusLiftBase hNF hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (existsBoundaryComponentDecomposition hNF hB) hBall hB

theorem windowConditionsOfConnectedBoundaryTorus (hNF : NormalizationFinite Λ) (hBall : BallRestrictsToOpenOfBase Λ p κ red s t φ) :
    WindowConditionsOfConnectedBoundaryTorus Λ p κ red s t φ := fun hB =>
  windowConditionsOfConnectedBoundaryTorus_of_chartAxioms Λ p κ red s t φ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (valuativePointProperties_of_frobeniusLiftBase hB)
    (modelProperties_of_frobeniusLiftBase hNF hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (existsBoundaryComponentDecomposition hNF hB) hBall hB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
