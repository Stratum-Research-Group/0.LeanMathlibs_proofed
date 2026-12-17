import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AlgClosedCountableValuedReduction
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.GoodBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy

def SemistableReductionThinCase (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → ¬ GoodBasis.thickness w K →
    LocalUniformization.HasPositiveCorank w K ∧ ∃ (l : IntermediateField k Ω) (T : Ω), IsTerminal w K l T

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy
