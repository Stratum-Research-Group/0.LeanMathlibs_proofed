import Foliation.AllRanks.Global.FieldCriterion.Statements

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Inputs

variable (K : IntermediateField k E)

def LocalFieldComparisonAtClosedPoint (X : Model k K) (π : IdealSheaf k K) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E → Algebra.IsAlgebraic K E →
  ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ x : Subalgebra k K, IsClosedPointIn Y x → ∀ A₀ : Subalgebra k K, IsAffineChart A₀ → spec A₀ ⊆ Y → x ∈ spec A₀ →
  ∀ (C B'' : Subalgebra k E) (Q'' : Ideal B''), Q''.IsPrime → Statement.mapToExtension K A₀ ≤ C → (∀ c ∈ C, IsIntegral (Statement.mapToExtension K A₀) c) →
    C ≤ B'' → Stages.IsNormalDomE B'' → Stages.IsEtaleOverAt C B'' (Stages.idealSet Q'') →
    (∀ b : K, b ∈ A₀ → ((b : E) ∈ Stages.idealSet Q'' ↔ b ∈ nonUnits x)) →
    ∃ N : InvariantIdeals.EtaleNeighborhood K Y, N.LiesOver x ∧ InvariantIdeals.fractionFieldIn B'' ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ InvariantIdeals.fractionFieldIn C ∧
      ∃ (B₃ : Subalgebra k E) (Q₃ : Ideal B₃), Q₃.IsPrime ∧ B'' ≤ B₃ ∧ N.etaleRing ≤ B₃ ∧ Stages.IsNormalDomE B₃ ∧
        Stages.idealSet Q₃ ∩ (B'' : Set E) = Stages.idealSet Q'' ∧ Stages.IsEtaleOverAt B'' B₃ (Stages.idealSet Q₃)

end Inputs

end Foliation.AllRanks.Global.FieldCriterion
