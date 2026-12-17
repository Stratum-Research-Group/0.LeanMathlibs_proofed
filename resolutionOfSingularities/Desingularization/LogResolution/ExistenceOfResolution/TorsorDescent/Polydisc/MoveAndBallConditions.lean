import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallPointCorrespondenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MoveAndBallConditions
open scoped BigOperators
open NNReal
section
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.OpenMovesArePolydiscPoints : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ (some N) →
  ∀ P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := V) X'.F X'.F.X,
    ∀ (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove (some N) X' P Q true →
      ∃ q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V q.1 < V.v S.ρ ∧ (∀ i, V.v ((q.2.2 i : O) - 1) < 1) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CorrespondsToPolydiscPoint S.c S.J S.boundaryValue S.h S.vb X'.v Q q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MovesFormBallWithBound : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ (some N) →
  ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (R₁ : Subalgebra k K'), P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X → R₁ ∈ X'.F.X → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁ →
  ∃ (n : ℕ) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (ι : R₁ →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h})),
    V.v π₀ < 1 ∧
    (∃ ψ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V 0 ψ₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι P ψ₀) ∧
    (∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove (some N) X' P Q true → ∃ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι Q ψ) ∧
    (∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → ∃ Q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves (some N) X' P, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι Q ψ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MovesFormBallWithoutBound : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ none →
  ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (R₁ : Subalgebra k K'), P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X → R₁ ∈ X'.F.X → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁ →
  ∃ (n : ℕ) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (ι : R₁ →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h})),
    V.v π₀ < 1 ∧
    (∃ ψ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V 0 ψ₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι P ψ₀) ∧
    (∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove none X' P Q true → ∃ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι Q ψ) ∧
    (∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → ∃ Q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves none X' P, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι Q ψ)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MoveAndBallConditions
