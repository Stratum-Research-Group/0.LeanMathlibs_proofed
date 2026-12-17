import Foliation.AllRanks.Global.Stages.ResolutionInCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification

universe u

def IntegralClosureDescendsAlongLocalEtale (k E : Type u) [Field k] [Field E] [Algebra k E] : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (B C : Subalgebra k E) (Q : Ideal B) (P : Ideal C), Q.IsPrime → P.IsPrime →
    IsNormalDomE B → IsNormalDomE C → IsEtaleOver B C → idealSet P ∩ (B : Set E) = idealSet Q →
    ∀ I : Set E, I ⊆ (locE B Q : Set E) →
      integralClosureIdeal (locE C P) I ∩ (locE B Q : Set E) ⊆ integralClosureIdeal (locE B Q) I

end Foliation.AllRanks.Global.Stages

end
