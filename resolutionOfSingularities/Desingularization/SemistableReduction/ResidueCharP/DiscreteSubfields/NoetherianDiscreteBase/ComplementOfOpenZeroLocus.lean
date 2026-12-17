import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CloseUpSpanFiniteness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.OpenComplementZeroLocus
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem complementOfOpenIsZeroLocus_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenIsZeroLocus.{u} vk :=
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints k (isCoherentAtChartsAndPoints_of_isDiscreteBase hD)
  have hG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties vk hB
  have hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties vk hB hG
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenSubspace.complementOfOpenIsZeroLocus_of_closeUpIsIdeal hB hG hV fun hV' hJ' W' =>
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties.isCoherentIdealSheaf_extendFrom_of_fg hB hV hV' hJ' W' fun _ hA _ => closeUpSpanFG_of_isDiscreteBase hD hV' hJ' hA

theorem complementOfOpenIsZeroLocus_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ComplementOfOpenIsZeroLocus vk :=
  fun _ _ _ _ L => complementOfOpenIsZeroLocus_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
