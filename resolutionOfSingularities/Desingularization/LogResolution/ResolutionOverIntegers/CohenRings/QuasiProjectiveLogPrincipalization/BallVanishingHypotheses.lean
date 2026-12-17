import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MixedCharToricHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TranscendentalExtensionLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.VanishingOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def IdentityTheoremOnBallsAtAllLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K) (T : CubeTower B.F),
    BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
    ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.EqZeroOfVanishesOnBall V (T.X' i).F
end

section
structure MixedCharResolutionHypothesesWithBallVanishing (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] : Prop where
  tChartCrit : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionOfFG Λ
  frobeniusLiftBaseProperty : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ →
    ∀ (p' : ℕ) [Fact p'.Prime] (κ' : Type u) [Field κ'] [CharP κ' p'] (red' : Λ →+* κ') (e' m' : ℕ) (s' : Fin e' → Λ)
      (t' : Fin m' → Λ) (φ' : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves Λ p' κ' red' s' t' φ'
  windowW : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ
  windowTW : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ
  ballVanish : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), IdentityTheoremOnBallsAtAllLevels Λ p κ red s t φ
  torsorBallChart : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
