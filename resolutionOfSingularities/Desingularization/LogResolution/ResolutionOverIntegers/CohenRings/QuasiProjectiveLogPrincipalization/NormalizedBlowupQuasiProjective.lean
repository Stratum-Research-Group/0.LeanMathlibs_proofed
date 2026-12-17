import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormalizedBlowupQuasiProjective
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

theorem normalizedBlowupPreservesQuasiProjective_of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames.NormalizedBlowupPreservesQuasiProjective Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup.normalizedBlowupPreservesQuasiProjective_of_chartAxioms (chartAxioms_of_frobeniusLiftBase hB) hNF (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormalizedBlowupQuasiProjective
