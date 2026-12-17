import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.LocalUniformizationComposition
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartComparison
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ExtensionInvariants
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic

def SemistableReductionMixedChar (X : ∀ (_ : ℕ) (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω], Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharZero k] (Ω : Type u) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) → w (p : Ω) < 1 → X p k Ω w

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic
