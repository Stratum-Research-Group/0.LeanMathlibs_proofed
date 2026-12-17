import Mathlib

universe u

namespace Foliation.Algebra

open UniformSpace

def CompletionSameValueGroupResidueField : Prop :=
  ∀ (K : Type u) [NormedField K] [IsUltrametricDist K],
    {r : ℝ | ∃ y : Completion K, y ≠ 0 ∧ ‖y‖ = r} = {r : ℝ | ∃ x : K, x ≠ 0 ∧ ‖x‖ = r} ∧
    ∀ y : Completion K, ‖y‖ ≤ 1 → ∃ x : K, ‖x‖ ≤ 1 ∧ ‖(x : Completion K) - y‖ < 1

def KurschakCompletionAlgClosed : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K],
    IsAlgClosed (Completion K) ∧
    {r : ℝ | ∃ y : Completion K, y ≠ 0 ∧ ‖y‖ = r} = {r : ℝ | ∃ x : K, x ≠ 0 ∧ ‖x‖ = r} ∧
    ∀ y : Completion K, ‖y‖ ≤ 1 → ∃ x : K, ‖x‖ ≤ 1 ∧ ‖(x : Completion K) - y‖ < 1

def ValuationRingHenselianOfAlgClosed : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (A : ValuationSubring K), HenselianLocalRing A

def UnitBallHenselianOfComplete : Prop :=
  ∀ (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K],
    HenselianLocalRing (NormedField.valuation (K := K)).valuationSubring

def KurschakHenselianFacts : Prop :=
  KurschakCompletionAlgClosed.{u} ∧ CompletionSameValueGroupResidueField.{u} ∧ ValuationRingHenselianOfAlgClosed.{u} ∧
    UnitBallHenselianOfComplete.{u}

end Foliation.Algebra
