import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs

open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

def tensorSpectrum (C N N' : Type u) [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N'] :
    Set (N ⊗[C] N' → ℝ) :=
  {x | (∀ a b, x (a * b) = x a * x b) ∧ (∀ a b, x (a + b) ≤ max (x a) (x b)) ∧
    ∀ (a : N) (b : N'), x (a ⊗ₜ b) = ‖a‖ * ‖b‖}

variable (p : ℕ)

def IsConnectedTensorSpectrum (C N : Type u) [NormedField C] [NormedField N] [NormedAlgebra C N] : Prop :=
  ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
    IsConnected (tensorSpectrum C N N')

structure IsCompleteAlgClosedBase (C : Type u) [NormedField C] : Prop where
  cpl : CompleteSpace C
  um : IsUltrametricDist C
  ac : IsAlgClosed C
  chr : CharP C p
  onto : ∀ r : ℝ, 0 ≤ r → ∃ c : C, ‖c‖ = r

def ConnectedTensorSpectrum : Prop :=
  ∀ (C N : Type u) [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N],
    IsCompleteAlgClosedBase p C → IsConnectedTensorSpectrum C N

end Desingularization.SemistableReduction.AlgClosedValuedFields
