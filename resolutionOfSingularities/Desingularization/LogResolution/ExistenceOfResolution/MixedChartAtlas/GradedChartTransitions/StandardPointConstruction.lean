import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.SameCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstruction
section

open NNReal

universe u

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstructionHyp (k : Type u) [CommRing k] (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K']
    (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K')
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)] : Prop :=
  1 ≤ N ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp N ∧ F₀.p = p ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ (some N) ∧
    (∃ M : Submonoid ℤ, IsLocalization M k) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstruction
