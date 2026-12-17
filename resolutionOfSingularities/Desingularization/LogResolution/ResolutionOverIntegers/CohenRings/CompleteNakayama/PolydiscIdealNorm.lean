import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscConstancyOfCompletedRadius
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltPolydiscConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem tiltPolydiscConstOfUntiltPolydiscConst (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : TiltPolydiscConstOfUntiltPolydiscConst V Λ kb hB :=
  tiltPolydiscConstOfUntiltPolydiscConst_of_chartAxioms V Λ kb hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hB)

theorem isConstantOnPolydiscsOfCompletedRadius (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ) : IsConstantOnPolydiscsOfCompletedRadius V Λ kb hB :=
  isConstantOnPolydiscsOfCompletedRadius_of_chartAxioms V Λ kb hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hB) (tiltPolydiscConstOfUntiltPolydiscConst V Λ kb hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
