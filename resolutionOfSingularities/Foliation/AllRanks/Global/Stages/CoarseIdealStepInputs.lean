import Foliation.AllRanks.Global.Stages.OneStepAssembly

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

def idealStalkE {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) (c : IdealSheaf k K)
    (R : Subalgebra k K) : Set E :=
  (fun f : K => (f : E)) '' c R

def IsLocalCoarseIdeal {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) {CS : ChartSystem k E K}
    {n : ℕ} (Yi : Model k K) (sys : StageSystem K CS n) (j : Subalgebra k E → Set E) (N' : ℕ) (c : IdealSheaf k K) : Prop :=
  IsCoherentIdeal Yi c ∧ 0 < N' ∧
  ∀ B : Subalgebra k E, ((IsEtaleChart K (sys.charts K) B ∧ IsSystemChart K (sys.charts K) B) ∨ ∃ a, B = sys.chart K a) →
    ∀ Q : Ideal B, Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K B Q R →
      integralClosureIdeal (locE B Q) (idealStalkE K c R) = integralClosureIdeal (locE B Q) (((Submodule.span B (j B)) ^ N' : Submodule B E) : Set E)

def LocalCoarseIdealExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∃ (N' : ℕ) (c : IdealSheaf k K), IsLocalCoarseIdeal K Yi sys j N' c

def PullbackIdealQuasiCoherent {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ c : IdealSheaf k K, IsCoherentIdeal Yi c →
    ∀ B : Subalgebra k E, IsEtaleChart K (sys.charts K) B → ∀ Q : Ideal B, Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K B Q R →
      idealStalkE K c R ⊆ spanIn (locE B Q) (idealOnChart K Yi c B)

def EtaleChartPrimesLieOverPoints {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ B : Subalgebra k E, IsEtaleChart K (sys.charts K) B → ∀ Q : Ideal B, Q.IsPrime → ∃ R ∈ Yi, LiesOverPoint K B Q R

end Foliation.AllRanks.Global.Stages

end
