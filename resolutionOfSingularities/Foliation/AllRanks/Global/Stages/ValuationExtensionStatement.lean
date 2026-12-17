import Foliation.AllRanks.Global.Stages.ResolutionInCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

def ValuationExtendsToIntegralClosure : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E], CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (R : Subalgebra k K) [IsLocalRing R], IsIntegrallyClosed R → IsFractionRing R K →
  ∀ (L : IntermediateField k E), (∀ x : K, (x : E) ∈ L) →
    FiniteDimensional K (IntermediateField.adjoin K (L : Set E)) →
  ∀ (M : Ideal (integralClosureIn K R L)), M.IsMaximal →
  ∀ (V : ValuationSubring K), (∀ x ∈ R, x ∈ V) →
    (∀ x : R, x ∈ IsLocalRing.maximalIdeal R → (x : K) ∈ V.nonunits) →
  ∃ W : ValuationSubring E, W.comap (algebraMap K E) = V ∧ (∀ x ∈ integralClosureIn K R L, x ∈ W) ∧
    ∀ x : integralClosureIn K R L, x ∈ M ↔ (x : E) ∈ W.nonunits

end Foliation.AllRanks.Global.Stages

end
