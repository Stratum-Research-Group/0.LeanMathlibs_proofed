import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientModelDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientModelDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem torsorIdealIsAdmissible_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels.TorsorIdealIsAdmissible Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Wp Vp hW hV'o hV'ne hV'inv hr hTH hTO hWp hVp hne hinv _
  exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.weightIdealProduct_isAdmissibleIdeal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN)
    ⟨hW, hV'o, hV'ne, hV'inv, hr, hTH, hTO, hWp, hVp, hne, hinv⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientModelDescent
