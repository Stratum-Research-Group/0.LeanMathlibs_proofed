import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StableNormConstantAlongMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ZariskiChartsOfWindows
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltContractionOfLiftsAndMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ContractionLocalBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.BoundaryTubeLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.HomogeneousComponentNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartFormsOnBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.BallMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

theorem ChartFormCorrespondence.twoLeInitialRadius_of_finiteNormalization
    (hFN : ∀ (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ)
      {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → FiniteNormalization Λ)
    (hZ : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) : TorusParameterExpansion.TwoLeInitialRadius.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd
  obtain ⟨⟨e, s, φ, hB⟩, hsc, -, hp, -, -, -, hW, ⟨⟨R, hR, h1⟩, -⟩, -⟩ := hstd
  obtain ⟨c, hRc, hδ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart.exists_zariskiChart_of_windowHypotheses hB (hFN p Λ kb red s t φ hB) (hZ Λ) F hp hsc hW hR h1
  have := hW.2.2.2.2.2.2.2 R hR h1 _ (hδ R hRc h1)
  obtain ⟨i, -⟩ := @StrictLogChart.xs_ne _ _ _ c.instCommRing c.C
  have := i.pos
  omega

theorem ChartFormCorrespondence.ballRepsConnected_of_twoLeInitialRadius (h2 : TorusParameterExpansion.TwoLeInitialRadius.{u}) : BallRepresentatives.BallRepsConnectedByMovesAndTorusUnits.{u} :=
  BallRepresentatives.ballMoves_of_chartBallEstimate h2 ChartFormCorrespondence.chartFormsCloseOfBall

theorem existsTiltContraction_of_twoLeInitialRadius (h2 : TorusParameterExpansion.TwoLeInitialRadius.{u}) (hS : StableNormConstAlongMoves.{u}) : ExistsTiltContractionOfStableIdeal.{u} :=
  existsTiltContractionOfStableIdeal_of_lifts_and_moves BallRepresentatives.localBallMoves BallRepresentatives.exists_lift_of_mem_boundaryTube BallRepresentatives.homogeneousComponentNormLe (ChartFormCorrespondence.ballRepsConnected_of_twoLeInitialRadius h2) BallRepresentatives.fiberRepsSameReductionOnChart hS

theorem existsTiltContraction_of_existsStrictChart (hZ : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) : ExistsTiltContractionOfStableIdeal.{u} :=
  existsTiltContraction_of_twoLeInitialRadius (ChartFormCorrespondence.twoLeInitialRadius_of_finiteNormalization (fun p _ Λ κ _ _ _ _ red e m s t φ hB =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB) hZ) stableNormConstAlongMoves

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
