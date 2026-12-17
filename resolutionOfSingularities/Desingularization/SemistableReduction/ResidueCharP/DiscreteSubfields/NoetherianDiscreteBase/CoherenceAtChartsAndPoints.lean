import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem isCoherentAtChartsAndPoints_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints vk := by
  intro K' _ _ A h I J _ _
  haveI : IsNoetherianRing A := h.elim (fun h => hD.isNoetherianRing_of_fg A h.1) (hD.isNoetherianRing_of_isPoint A)
  exact ⟨IsNoetherian.noetherian _, IsNoetherian.noetherian _⟩

theorem isCoherentAtChartsAndPoints_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints vk :=
  fun _ _ _ _ L => isCoherentAtChartsAndPoints_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
