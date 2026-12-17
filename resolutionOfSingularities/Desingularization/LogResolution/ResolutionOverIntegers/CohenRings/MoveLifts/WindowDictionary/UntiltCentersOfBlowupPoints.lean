import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CentersOfBlowupPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

theorem hasUntiltCenterOfBlowupPoint_of_finiteNormalization (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hFN : FiniteNormalization Λ) :
    HasUntiltCenterOfBlowupPoint Λ p κ red s t φ :=
  blowupPointIsCenterOfUntiltPoint_of_finiteNormalization Λ p κ red s t φ hFN

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
