import Foliation.AllRanks.Global.Stages.DerivationsPreserveCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages Desingularization.LogRegularModels Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def DivisorialDerivationsExpand (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) : Prop :=
  ∀ a, ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn (sys.chart K a)) (WithTop ℤ),
    InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn (sys.chart K a)) (sys.chart K a) (idealOnChart K X π (sys.chart K a)) μ →
    ∀ θ ∈ InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn (sys.chart K a)) μ,
      ∃ c : Fin (sys.datum a).Δ.rank → E, (∀ j, c j ∈ InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn (sys.chart K a)) μ) ∧
        ∀ m, θ ((sys.datum a).π m) = ∑ j, c j * (sys.datum a).π ((sys.datum a).Δ.derivation j m)

def HasLiftAndDivisorialExpansion (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    {CS : ChartSystem k E K} {n : ℕ} (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n) : Prop :=
  ∀ i ≤ S.length, HasDerivationLift K F X π (sys i) ∧ DivisorialDerivationsExpand K F X π (sys i)

def FinalStageConclusionOfLift (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys → HasLiftAndDivisorialExpansion K F X π S sys →
      (sys S.length).AllFinished K → LastStageGoodPointCharts K Good F X π S

def FinalChartsGoodNearPrimes (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys → HasLiftAndDivisorialExpansion K F X π S sys →
      (sys S.length).AllFinished K →
      ∀ a (Q : Ideal ((sys S.length).chart K a)), Q.IsPrime →
        ∃ g ∈ (sys S.length).chart K a, g ∉ idealSet Q ∧ Good K F X π (awayE ((sys S.length).chart K a) g)

def FinalPointsHaveGoodEtaleCharts (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      (∀ a (Q : Ideal ((sys S.length).chart K a)), Q.IsPrime →
        ∃ g ∈ (sys S.length).chart K a, g ∉ idealSet Q ∧ Good K F X π (awayE ((sys S.length).chart K a) g)) →
      LastStageGoodPointCharts K Good F X π S

theorem finalStageConclusionOfLift_of_charts_points (Good : CoverGoodness k E) (hLoc : FinalChartsGoodNearPrimes Good) (hAdm : FinalPointsHaveGoodEtaleCharts Good) : FinalStageConclusionOfLift Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hpin hfin
  exact hAdm hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch
    (hLoc hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch hpin hfin)

end Foliation.AllRanks.Global.Stages
