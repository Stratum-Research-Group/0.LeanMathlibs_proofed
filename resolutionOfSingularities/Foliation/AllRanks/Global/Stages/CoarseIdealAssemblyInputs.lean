import Foliation.AllRanks.Global.Stages.CoarseIdealData
import Foliation.AllRanks.Global.Stages.ChartLocalFiniteness

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

def IsStableFieldContainingCharts {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) {CS : ChartSystem k E K}
    {n : ℕ} (sys : StageSystem K CS n) (L : IntermediateField K E) : Prop :=
  FiniteDimensional K L ∧ (∀ σ : E ≃ₐ[K] E, ∀ x ∈ L, σ x ∈ L) ∧ ∀ a, ∀ x ∈ sys.chart K a, x ∈ L

def StableFieldContainingChartsExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∃ L : IntermediateField K E, IsStableFieldContainingCharts K sys L

def ChartIdealsAgreeOnValuationRings {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → ∀ a b (σ τ : E ≃ₐ[K] E),
      autImage K σ (sys.chart K a) ≤ O → autImage K τ (sys.chart K b) ≤ O →
        Submodule.span O (σ '' j (sys.chart K a)) = Submodule.span O (τ '' j (sys.chart K b))

def BasicOpenPiecesCoverIntegralClosure {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∀ L : IntermediateField K E, IsStableFieldContainingCharts K sys L →
    ∀ A : Subalgebra k K, IsAffineChart A → spec A ⊆ Yi →
    ∀ m : Ideal (integralClosureIn K A (L.restrictScalars k)), m.IsMaximal →
      ∃ a, ∃ σ : E ≃ₐ[K] E, ∃ H ∈ integralClosureIn K A (L.restrictScalars k), H ∉ idealSet m ∧ H ≠ 0 ∧
        autImage K σ (sys.chart K a) ≤ awayE (integralClosureIn K A (L.restrictScalars k)) H

def ChartIdealFinitelyGenerated {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∀ a, j (sys.chart K a) ⊆ sys.chart K a ∧ (∃ f ∈ j (sys.chart K a), f ≠ 0) ∧
      ∃ G : Set E, G.Finite ∧ G ⊆ j (sys.chart K a) ∧ j (sys.chart K a) ⊆ spanIn (sys.chart K a) G

end Foliation.AllRanks.Global.Stages

end
