import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.DistanceViaDerivation
import Desingularization.LogResolution.UniformizationStates.TaylorStarData
import Desingularization.LogResolution.UniformizationStates.TerminalPresentation
import Desingularization.LogResolution.UniformizationStates.SeparatingOrthoPBasis
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

theorem taylorMapBound_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    TaylorMapBound k p := by
  intro K _ _ n τ hτ
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨T, hT0, hT1⟩ := exists_taylorMap_of_isPBasis (k := k) (p := p) τ hτ
  refine ⟨T, hT0, hT1, ?_⟩
  intro v c hc hO g I
  exact valuation_coeff_taylorMap_mul_prod_le v τ T hT0 hT1 c hc hO g I

theorem existsOrthoPBasisOfThick_of_purelyInsepDistBound {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : ExistsAlgClosedIsometricEmbedding k) (h4 : IsTrueOverAlgClosedValuedFields k fun Ω _ _ w => LocalMonomialization.PurelyInsepDistBound k Ω w p) : ExistsOrthoPBasisOfThick k p := by
  intro K _ _ v hfin hthick c hc
  obtain ⟨Ω, _, _, _, w, f, hf⟩ := hA K v
  have h4w := h4 Ω w
  exact exists_isOrthoPBasis_isSeparatingBasis K v hfin hthick c hc w f hf h4w

end Desingularization.LogResolution.AlgClosedValuedFields
