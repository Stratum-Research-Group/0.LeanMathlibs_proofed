import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationOfRestriction
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationToRestriction
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

theorem localMonomializationIffAmbient_of_restrict {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hI : LocalUniformizationOfRestrict k Ω w) (hO : LocalUniformizationToRestrict k Ω w) : Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationIffAmbient k Ω w :=
  fun K hK => ⟨hI K hK.1, hO K hK.1⟩

end Desingularization.SemistableReduction.Charts
