import Foliation.AllRanks.Global.Stages.CoarseIdealStepInputs
import Foliation.AllRanks.Global.Stages.IntegralClosureEtaleDescent

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

def CoarseIdealAtConstructedCharts {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∃ (N' : ℕ) (c : IdealSheaf k K), IsCoherentIdeal Yi c ∧ 0 < N' ∧
      ∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (sys.chart K a) Q R →
        integralClosureIdeal (locE (sys.chart K a) Q) (idealStalkE K c R) =
          integralClosureIdeal (locE (sys.chart K a) Q)
            (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E)

end Foliation.AllRanks.Global.Stages

end
