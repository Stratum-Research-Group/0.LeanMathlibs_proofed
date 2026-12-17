import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsIsometricEmbeddingIntoCompleteAlgClosed : Prop :=
  ∀ (H : Type u) [Field H] [CharP H p] (v : Valuation H ℝ≥0),
    ∃ (Ω : Type u) (_ : Field Ω) (_ : CharP Ω p) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0) (f : H →+* Ω),
      ThickLocalUniformization.IsCompleteValuation w ∧ ∀ a : H, w (f a) = v a

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
