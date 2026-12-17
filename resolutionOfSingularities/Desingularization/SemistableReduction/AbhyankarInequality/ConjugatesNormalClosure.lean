import Desingularization.SemistableReduction.AbhyankarInequality.IntermediateFieldInclusion
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.ConjugatesNormalClosure

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

noncomputable def conjugatesNormalClosure (H C : IntermediateField k Ω) : IntermediateField H Ω :=
  ⨆ c : C, adjoin H ((minpoly H (c : Ω)).rootSet Ω)

instance instNormalConjugatesNormalClosure (H C : IntermediateField k Ω) : Normal H (conjugatesNormalClosure H C) :=
  IntermediateField.normal_iSup (h := fun c => Normal.of_isSplittingField (p := minpoly H (c : Ω))
    (hFEp := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)))

end Desingularization.SemistableReduction.ImmediateExtensions.ConjugatesNormalClosure
