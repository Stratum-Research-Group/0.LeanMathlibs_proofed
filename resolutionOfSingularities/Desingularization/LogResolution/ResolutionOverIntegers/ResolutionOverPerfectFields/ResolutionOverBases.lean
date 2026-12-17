import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution

noncomputable abbrev intPrimeToSubmonoid (p : ℕ) : Submonoid (ULift.{u} ℤ) :=
  Submonoid.comap ((Int.castRingHom (ZMod p)).comp ULift.ringEquiv.toRingHom).toMonoidHom
    (IsUnit.submonoid (ZMod p))

abbrev intLocalizationAtPrime (p : ℕ) [Fact p.Prime] : Type u := Localization (intPrimeToSubmonoid.{u} p)

end Desingularization.LogResolution.ExistenceOfResolution
