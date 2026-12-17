import Foliation.AllRanks.Global.InvariantIdeals.EtaleLogDerivationFreeness

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open InvariantIdeals

def DivisorialValuationExtendsAlongEtale (k E : Type u) [Field k] [Field E] [Algebra k E] : Prop :=
  CharZero k → IsAlgClosed k → IsAlgClosed E →
  ∀ (C' Cc : Subalgebra k E), C'.FG → IsIntegrallyClosed Cc → ∀ h : C' ≤ Cc, IsEtaleInclusion h →
  (∀ x : E, IsAlgebraic (fractionFieldIn C') x) →
  ∀ μ : AddValuation (fractionFieldIn C') (WithTop ℤ), Statement.CompleteModels.IsDivisorial k μ → (∀ x ∈ C', x ∈ valuationRingIn (fractionFieldIn C') μ) →
  ∀ Q : Ideal Cc, Q.IsPrime → (∀ a ∈ C', ((∃ ha : a ∈ Cc, (⟨a, ha⟩ : Cc) ∈ Q) ↔ a ∈ valuationMaximalIdealIn (fractionFieldIn C') μ)) →
  ∃ ν : AddValuation (fractionFieldIn Cc) (WithTop ℤ), Statement.CompleteModels.IsDivisorial k ν ∧ (∀ x ∈ Cc, x ∈ valuationRingIn (fractionFieldIn Cc) ν) ∧
    ∃ e : ℕ, 0 < e ∧ ∀ x : fractionFieldIn C', ν (IntermediateField.inclusion (fractionFieldIn_le_of_le h) x) = e • μ x

end Foliation.AllRanks.Global.LocalGoodness
