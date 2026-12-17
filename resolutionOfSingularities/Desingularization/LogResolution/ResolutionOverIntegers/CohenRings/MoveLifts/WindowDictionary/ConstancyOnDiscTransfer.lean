import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UnitBallConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncPrincipalViaNormalizedBlowup
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltIdealCorrespondence

theorem constOnDiscIffLiftConstOnDisc_of_normalizedBlowup (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) : ConstOnDiscIffLiftConstOnDisc p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ P P' hP hr hτ hP' hsnc
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.isConstOnUnitBall_normalizedBlowup_iff_liftIdeal hN hstd yy hI hJ hP hr hτ hP' hsnc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltIdealCorrespondence
