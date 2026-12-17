import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.TransitionMatrixExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

universe u

theorem existsLocalBaseTransition_of_existsBaseChartTransitionMatrix (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsBaseChartTransitionMatrix k) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsTransitionMatrixOfBaseTransition k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.ExistsLocalBaseTransition k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp hN hp hB0 hk hAC hStd r₁ r₂ R₁ R₂ R D₁ D₂ h1 h2 hz
  obtain ⟨h, hA, Jb, mb, he, hu, hJ⟩ := hB K K' p κ red t F₀ N X' V O Vp hN hp hB0 hk hAC hStd r₁ r₂ R₁ R₂ R D₁ D₂ h1 h2 hz
  exact hT K K' p κ red t F₀ N X' V O Vp hN hp hB0 hk hAC hStd r₁ r₂ R₁ R₂ R D₁ D₂ h1 h2 hz h hA Jb mb he hu hJ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
