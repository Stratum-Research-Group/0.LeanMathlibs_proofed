import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlmostOrthogonalPBasisExistence
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassDivisorDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.LocalUniformizationOfFamilies
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
open Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis

theorem existsTaylorMapWithHasseBound {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsTaylorMapWithHasseBound k p := by
  intro K _ _ n τ hτ
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨T, hT0, hT1⟩ := exists_taylor_algHom τ hτ.1 hτ.2
  exact ⟨T, hT0, hT1, fun v c hc hO g I => valuation_coeff_taylor_mul_prod_le v τ T hT0 hT1 c hc hO g I⟩

theorem existsAlmostOrthogonalPBasis_of_pthRootInfDistLe {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : ExistsIsometricEmbeddingAlgClosed k) (h4 : ForAllAlgClosedValued k fun Ω _ _ w => LocalMonomialization.PthRootInfDistLe k Ω w p) : ExistsAlmostOrthogonalPBasis k p := by
  intro K _ _ v hfin hthick c hc
  obtain ⟨Ω, _, _, _, w, f, hf⟩ := hA K v
  exact exists_isAlmostOrthogonalPBasis_isSeparatingBasis K v hthick c hc w f hf (h4 Ω w)

end Desingularization.SemistableReduction.AlgClosedValuedFields
