import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u

theorem sncPrincipalIffRegularMonomial_of_frobeniusLiftBase (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncPrincipalIffRegularMonomial_of_isRegularLocalRingOfSnc Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.isRegularLocalRingOfSnc Λ hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
