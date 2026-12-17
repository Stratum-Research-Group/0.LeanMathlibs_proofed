import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FrameEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u

theorem equivariancePreservedOnRadiusTorsors_of_frames (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)
    (h : EquivariancePreservedOverBase k p κ red sb tb φ) : RadiusTorsorAtLevel.EquivariancePreservedOnRadiusTorsors k p κ red sb tb φ :=
  fun hB K _ _ _ O _ _ _ V B T h1 h2 h3 i _ D => h hB K O V B T h1 h2 h3 (i + 1) D.K₂ D.X2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
