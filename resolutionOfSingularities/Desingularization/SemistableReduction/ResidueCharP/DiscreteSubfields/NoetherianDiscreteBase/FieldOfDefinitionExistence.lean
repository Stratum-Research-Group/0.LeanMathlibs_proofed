import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem IsDiscreteBase.isFieldOfDefinition_top_of_essFiniteType {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) {K : Type u} [Field K] [Algebra k K]
    (h : Algebra.EssFiniteType k K) : Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition vk (⊤ : Subfield K) where
  fg := by
    obtain ⟨S, hS⟩ := IntermediateField.fg_top_iff.2 h
    refine ⟨S, ?_⟩
    have h1 := congrArg IntermediateField.toSubfield hS
    rw [IntermediateField.adjoin_toSubfield] at h1
    rw [show Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk = ⊤ from hD, Subfield.coe_top, Set.image_univ, h1]
    rfl
  gen := eq_top_iff.2 fun x _ => Subfield.subset_closure (Or.inl trivial)
  ld := fun _ _ c _ hc h => ⟨c, fun _ => trivial, hc, h⟩

theorem existsFieldOfDefinition_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk :=
  fun h => ⟨⊤, hD.isFieldOfDefinition_top_of_essFiniteType h⟩

theorem existsFieldOfDefinition_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk := fun _ _ _ _ L => existsFieldOfDefinition_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
