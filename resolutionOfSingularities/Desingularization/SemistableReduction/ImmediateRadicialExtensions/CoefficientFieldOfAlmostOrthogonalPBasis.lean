import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseSubfieldHenselization
open scoped NNReal
open IntermediateField

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
open Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

theorem existsCoefficientField_of_existsAlmostOrthogonalPBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}
    (_hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hO : ExistsAlmostOrthogonalPBasis k p) (hDE : ImmediateExtensions.DerivationExtendsToSeparable k Ω w) (hHenselImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) : ExistsCoefficientField k Ω w := by
  intro L hL hT θ ρ c0 A W hS hD hDv
  obtain ⟨l, n, ut, hEFT, hsub, happ, hdense, hutL, htr, halg, hind⟩ := exists_coefficientField_of_isWeierstrassDivisor hO L hL hS hD hDv
  have hdL := dense_of_dense_of_forall_eq_div L (l ⊔ k⟮(W : Ω)⟯) A hD.2.1 hdense
  have hs := forall_isSeparable_sup_adjoin_of_dense hDE hHenselImmediateIdempotent L l hL hT hEFT hsub W.2 hdL
  exact ⟨l, hEFT, trdeg_add_one_eq_of_isSeparable L l ut W.2 hutL htr halg hind hs,
    henselization_eq_of_isSeparable_of_dense hHenselImmediateIdempotent L _ l rfl hsub W.2 hs hdL, hsub, happ⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields
