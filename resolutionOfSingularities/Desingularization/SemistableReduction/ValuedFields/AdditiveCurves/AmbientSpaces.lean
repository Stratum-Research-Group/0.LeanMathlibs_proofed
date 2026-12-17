import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (k : Type u) [Field k]

def AmbientSpaces (X : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω], Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), X Ω w

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
