import Mathlib

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def NormalizationFiniteOverDVRCharZero : Prop :=
  ∀ (O K : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [CharZero K] [Algebra O K]
    [FaithfulSMul O K] (A : Subalgebra O K), A.FG → (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) →
    Module.Finite A (integralClosure A K)

end Desingularization.SemistableReduction.LevelIdeals
