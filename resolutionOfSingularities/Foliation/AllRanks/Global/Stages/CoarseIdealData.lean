import Foliation.AllRanks.Global.Stages.CoarseLocalizationInputs
import Foliation.AllRanks.Global.Stages.CoarseIdealValuationRing

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

def IsCoarseIdealData {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) {CS : ChartSystem k E K}
    {n : ℕ} (Yi : Model k K) (sys : StageSystem K CS n) (j : Subalgebra k E → Set E) (d : ℕ)
    (JJ : Subalgebra k K → Set E) : Prop :=
  ∀ A : Subalgebra k K, IsAffineChart A → spec A ⊆ Yi →
    (JJ A).Finite ∧ (∃ f ∈ JJ A, f ≠ 0) ∧
    (∀ f ∈ JJ A, (minpoly K f).natDegree ≤ d ∧ ∀ m, (minpoly K f).coeff m ∈ A) ∧
    (∀ σ : E ≃ₐ[K] E, ∀ f ∈ JJ A, σ f ∈ JJ A) ∧
    (∀ R ∈ spec A, ∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → LiesOverPoint K (sys.chart K a) Q R →
      ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → locE (sys.chart K a) Q ≤ O →
        Submodule.span O (JJ A) = Submodule.span O (j (sys.chart K a))) ∧
    (∀ A' : Subalgebra k K, IsAffineChart A' → spec A' ⊆ Yi → ∀ R ∈ spec A, R ∈ spec A' →
      ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → Statement.mapToExtension K R ≤ O →
        Submodule.span O (JJ A) = Submodule.span O (JJ A'))

def CoarseIdealDataExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∃ (d : ℕ) (JJ : Subalgebra k K → Set E), IsCoarseIdealData K Yi sys j d JJ

end Foliation.AllRanks.Global.Stages

end
