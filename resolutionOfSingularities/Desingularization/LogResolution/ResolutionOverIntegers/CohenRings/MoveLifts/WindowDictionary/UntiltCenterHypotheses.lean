import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
abbrev HasSupremumConstantOnClosedBall : Prop := SupremumConstantOnClosedBall Λ p κ red s t φ
abbrev HasSupremumPowOfHomogeneousIdealNorm : Prop := SupremumIsPowerOfHomogeneousIdealNorm Λ p κ red s t φ
abbrev HasUntiltIdealNormLeSupremum : Prop := UntiltIdealNormLeSupremum Λ p κ red s t φ
abbrev HasSupremumEqIdealNormOnMoveClosedSet : Prop := SupremumEqIdealNormOfMoveClosedSet Λ p κ red s t φ
abbrev HasUntiltCenterOfBlowupPoint : Prop := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase Λ p κ red s t φ
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
