import Desingularization.LogResolution.UniformizationStates.PolynomialActions
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

variable (k : Type u) [Field k]

def IsTrueOverAlgClosedValuedFields (X : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω], Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), X Ω w

end Desingularization.LogResolution.AlgClosedValuedFields
