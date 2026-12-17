import Foliation.AllRanks.Global.Stages.ResolutionInCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages

universe u

def integralClosureSubalgebra {k E : Type u} [Field k] [Field E] [Algebra k E] (F : Subalgebra k E) : Subalgebra k E :=
  (integralClosure F E).restrictScalars k

def PrimesOverConjugateInIntegralClosure : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E], CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F0 S : Subalgebra k E), (∀ a : K, (a : E) ∈ fracE F0) → IsNormalDomE F0 → F0 ≤ S → S.FG →
  ∀ (Q : Ideal S) (PP : Ideal (integralClosureSubalgebra F0)), Q.IsPrime → PP.IsPrime →
    idealSet PP ∩ (F0 : Set E) = idealSet Q ∩ (F0 : Set E) →
  ∃ τ : E ≃ₐ[K] E, (∀ x ∈ IntermediateField.adjoin k (F0 : Set E), τ x = x) ∧
    ∀ x ∈ S, IsIntegral F0 x → (τ x ∈ idealSet PP ↔ x ∈ idealSet Q)

end Foliation.AllRanks.Global.Stages

end
