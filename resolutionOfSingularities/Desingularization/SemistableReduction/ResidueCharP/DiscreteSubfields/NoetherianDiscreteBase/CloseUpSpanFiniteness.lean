import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.NoetherianSpans
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem closeUpSpanFG_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CloseUpSpanFG vk := by
  intro K _ _ V J _ _ A hA
  obtain ⟨T, -, h⟩ := exists_finset_subset_span_eq (hD.isNoetherianRing_of_fg A hA.1) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A) (fun f hf => hf.1)
  exact ⟨T, T.finite_toSet, h⟩

theorem closeUpSpanFG_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CloseUpSpanFG vk := fun _ _ _ _ L => closeUpSpanFG_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
