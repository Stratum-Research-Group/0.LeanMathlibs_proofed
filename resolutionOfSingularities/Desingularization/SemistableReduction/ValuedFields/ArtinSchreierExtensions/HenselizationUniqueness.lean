import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationIsometry
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationComplete
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem henselizations_isomorphic {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p]
    (hw : trivialValuation k Ω w) (hHBasic : HenselizationUniversalProperty k Ω w) : HenselizationHasIsomorphicValueGroup k Ω w := by
  intro F E hE
  exact HenselizationCompletionIsometry.isometry_of_henselization w E p ((hHBasic F).2.2.2 E hE).2.1

theorem valuedIso_lift {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : trivialValuation k Ω w) : IsomorphismLifts k Ω w := by
  intro F hG
  refine ⟨?_, fun L hFL hL => HenselizationCompletionIsometry.isometry_lift hG hFL hL⟩
  ext a
  exact ⟨fun h => HenselizationCompletionIsometry.henselization_le hG h, fun h => HenselizationCompletionIsometry.self_le_henselization h⟩

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
