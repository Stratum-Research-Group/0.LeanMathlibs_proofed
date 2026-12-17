import Foliation.AllRanks.Global.Stages.ResolutionInCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages

universe u

def GaloisTwistIntoLocalRingExists : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E], CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (C F0 Nn B'' : Subalgebra k E), (∀ a : K, (a : E) ∈ fracE C) → C ≤ F0 → IsNormalDomE F0 → F0 ≤ Nn →
    F0 ≤ B'' → B''.FG →
  ∀ (Q'' : Ideal B'') (P'' : Ideal Nn), Q''.IsPrime → P''.IsPrime → IsEtaleOverAt C B'' (idealSet Q'') →
    idealSet P'' ∩ (F0 : Set E) = idealSet Q'' ∩ (F0 : Set E) →
  ∃ τ : E ≃ₐ[K] E, (∀ x ∈ IntermediateField.adjoin k (F0 : Set E), τ x = x) ∧
    ∃ (Lo : Subalgebra k E) (mLo : Ideal Lo), mLo.IsPrime ∧ Nn ≤ Lo ∧ idealSet mLo ∩ (Nn : Set E) = idealSet P'' ∧
      (∀ x ∈ Lo, x ∉ idealSet mLo → x⁻¹ ∈ Lo) ∧ (∀ x : E, IsIntegral Lo x → x ∈ Lo) ∧
      ∀ x ∈ B'', τ x ∈ Lo ∧ (τ x ∈ idealSet mLo ↔ x ∈ idealSet Q'')

end Foliation.AllRanks.Global.Stages

end
