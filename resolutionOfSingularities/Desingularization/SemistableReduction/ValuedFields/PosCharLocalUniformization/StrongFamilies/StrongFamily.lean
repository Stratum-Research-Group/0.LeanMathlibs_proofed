import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.StrongFamily

def IsThick (C : Type u) {L : Type u} [Field C] [Field L] [Algebra C L] (v : Valuation L ℝ≥0) : Prop :=
  ∀ D : Derivation C L L, ∃ M : ℝ≥0, ∀ g : L, v (D g) ≤ M * v g

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.StrongFamily
