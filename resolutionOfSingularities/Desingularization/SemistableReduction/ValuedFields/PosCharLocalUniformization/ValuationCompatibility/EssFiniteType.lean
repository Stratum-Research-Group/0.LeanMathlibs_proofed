import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
open IntermediateField
open scoped NNReal algebraAdjoinAdjoin

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem essFiniteType_of_residueField {Ω : Type u} [Field Ω] (C : Subfield Ω) : grothendieckGroupEssFiniteType C := by
  intro r s x W θ
  classical
  let S : Finset Ω := Finset.univ.image x ∪ Finset.univ.image W ∪ {θ}
  have hS : (S : Set Ω) = Set.range x ∪ Set.range W ∪ {θ} := by
    ext a
    simp [S]
  have : Algebra.FiniteType C (Algebra.adjoin C (S : Set Ω)) :=
    .adjoin_of_finite S.finite_toSet
  have : Algebra.EssFiniteType (Algebra.adjoin C (S : Set Ω)) (adjoin C (S : Set Ω)) :=
    .of_isLocalization _ (nonZeroDivisors _)
  have : Algebra.EssFiniteType C (adjoin C (S : Set Ω)) :=
    .comp _ (Algebra.adjoin C (S : Set Ω)) _
  unfold grothendieckGroup
  rw [← hS]
  exact this

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm
