import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.RegularSystemOfParametersOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularLocusOpenness
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

theorem regularSystemOfParametersOpen_of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularSystemOfParametersOpen Λ :=
  regularSystemOfParametersOpen_of_regularLocusOpen hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularLocusOpenOfBase p Λ κ red e m s t φ hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
