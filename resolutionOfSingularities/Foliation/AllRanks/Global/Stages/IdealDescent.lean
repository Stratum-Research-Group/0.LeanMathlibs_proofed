import Foliation.AllRanks.Global.Stages.StageSystemAssembly

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification

universe u

def EtaleDescentOfIdeals : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E], IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (CS : ChartFamily k E) (jA : CS.ι → Set E),
    (∀ a, (∃ I : Ideal (CS.chart a), jA a = idealSet I) ∧ ∃ f ∈ jA a, f ≠ 0) →
    (∀ a a' (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (CS.chart a) (CS.chart a') σ)), P''.IsPrime →
      IsEtaleOverAt (CS.chart a) (fibreProductNormalization K (CS.chart a) (CS.chart a') σ) (idealSet P'') ∧
      IsEtaleOverAt (autImage K σ (CS.chart a')) (fibreProductNormalization K (CS.chart a) (CS.chart a') σ) (idealSet P'')) →
    (∀ a a' (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (CS.chart a) (CS.chart a') σ)), P''.IsPrime →
      ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧
        fibreProductNormalization K (CS.chart a) (CS.chart a') σ ≤ B'' ∧ IsNormalDomE B'' ∧
        idealSet Q'' ∩ (fibreProductNormalization K (CS.chart a) (CS.chart a') σ : Set E) = idealSet P'' ∧
        IsEtaleOverAt (CS.chart a) B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (CS.chart a')) B'' (idealSet Q'') ∧
        spanIn (locE B'' Q'') (jA a) = spanIn (locE B'' Q'') (σ '' jA a')) →
    ∃ j : Subalgebra k E → Set E, IsIdealSheaf K CS j ∧ ∀ a, j (CS.chart a) = jA a

end Foliation.AllRanks.Global.Stages

end
