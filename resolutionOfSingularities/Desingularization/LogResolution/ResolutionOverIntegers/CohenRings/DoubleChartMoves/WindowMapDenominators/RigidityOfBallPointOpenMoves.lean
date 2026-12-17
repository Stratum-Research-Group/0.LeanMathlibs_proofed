import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowMapRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowDataOfBallRingMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowMapOfWindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BaseLiftReading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallRingMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.MonomialBaseRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsWindowMapOfMonomialBase_of_ballPointIsOpenMove (hP : BallPointIsOpenMoveOfMonomialBase Λ p κ red s t φ) : ExistsWindowMapOfMonomialBase Λ p κ red s t φ :=
  windowMapOfWindowDataAndReading Λ p κ red s t φ
    (existsWindowDataOfMonomialBase_of_existsBallRingMap Λ p κ red s t φ (fun O _ _ _ Vp nB l SB _ => existsBallRingMap p O Vp nB l SB) hP)
    (existsWindowMapOfWindowData Λ p t) (fun _ _ _ _ Vp nB l SB _ => baseLiftReadAtBallPoint Vp nB l SB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.isRigidOnNaturalChartsOfMonomialBase_of_ballPointIsOpenMove (hP : BallPointIsOpenMoveOfMonomialBase Λ p κ red s t φ) (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
      [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
      (V : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → IsRigidOnNaturalChartsOfMonomialBase p F₀ N X' V Vp :=
  isRigidOnNaturalChartsOfMonomialBase_of_existsWindowMap Λ p κ red s t φ (existsWindowMapOfMonomialBase_of_ballPointIsOpenMove Λ p κ red s t φ hP) hB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
