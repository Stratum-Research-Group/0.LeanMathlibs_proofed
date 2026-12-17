import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.NoetherianSpans
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem coeffSpanFGOfFiniteLevel_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk := by
  intro K _ _ σ R F hR _ hF
  obtain ⟨T, -, h⟩ := exists_finset_subset_span_eq (hD.isNoetherianRing_of_isPoint_or_isAffineChart hR) (Set.range fun d => MvPowerSeries.coeff d F) (by rintro _ ⟨d, rfl⟩; exact hF d)
  exact ⟨T, T.finite_toSet, h⟩

theorem coeffSpanFGOfFiniteLevel_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk := fun _ _ _ _ L => coeffSpanFGOfFiniteLevel_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
