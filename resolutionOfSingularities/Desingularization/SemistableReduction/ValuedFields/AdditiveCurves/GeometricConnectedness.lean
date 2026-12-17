import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

def specPair (C N N' : Type u) [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N'] :
    Set (N ⊗[C] N' → ℝ) :=
  {x | (∀ a b, x (a * b) = x a * x b) ∧ (∀ a b, x (a + b) ≤ max (x a) (x b)) ∧
    ∀ (a : N) (b : N'), x (a ⊗ₜ b) = ‖a‖ * ‖b‖}

variable (p : ℕ)

def IsConnectedAt (C N : Type u) [NormedField C] [NormedField N] [NormedAlgebra C N] : Prop :=
  ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
    _root_.IsConnected (specPair C N N')

structure BaseData (C : Type u) [NormedField C] : Prop where
  cpl : CompleteSpace C
  um : IsUltrametricDist C
  ac : IsAlgClosed C
  chr : CharP C p
  onto : ∀ r : ℝ, 0 ≤ r → ∃ c : C, ‖c‖ = r

def FibersConnected : Prop :=
  ∀ (C N : Type u) [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N],
    BaseData p C → IsConnectedAt C N

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
