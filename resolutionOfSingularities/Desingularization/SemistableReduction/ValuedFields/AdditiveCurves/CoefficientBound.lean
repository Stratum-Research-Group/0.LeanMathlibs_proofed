import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DenseSubfield
open scoped NNReal
open IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

theorem coeff_bound {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}
    (_hw : ValuedFieldExtensions.trivialValuation k Ω w) (hO : ExistsAdaptedBasis k p) (hDE : ValuedFieldExtensions.DerivationExtends k Ω w) (hHenselizationUniversal : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) : CoefficientCondition k Ω w := by
  intro L hL hT θ ρ c0 A W hS hD hDv
  obtain ⟨l, n, ut, hEssFiniteType, hsub, happ, hdense, hutL, htr, halg, hind⟩ :=
    coeff_lift hO L hL hS hD hDv
  have hdL := dense_subfield L (l ⊔ k⟮(W : Ω)⟯) A hD.2.1 hdense
  have hs := isSeparable_subfield hDE hHenselizationUniversal L l hL hT hEssFiniteType hsub W.2 hdL
  refine ⟨l, hEssFiniteType, ?_, ?_, hsub, happ⟩
  · exact transcendenceDegree_residueField_eq L l ut W.2 hutL htr halg hind hs
  · exact henselization_eq_of_dense hHenselizationUniversal L _ l rfl hsub W.2 hs hdL

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
