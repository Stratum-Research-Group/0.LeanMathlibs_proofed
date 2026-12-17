import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ExtendedIdealSupport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteGenerationOfCloseUpSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem extendByClosureProperties_of_closeUpSpanFG (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hVr : VarietyProperties vk) (hCu : CloseUpSpanFG vk) : ExtendByClosureProperties vk := by
  intro K _ _ V W J hW hV hJ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isCoherentIdealSheaf_extendFrom_of_fg hB hVr hV hJ W (fun _ hA _ => hCu hV hJ hA)
  · exact fun R hR => extendFrom_eq_of_mem hB hVr hV hJ hR
  · exact fun π hπ hcos => isCosupportedIn_extendFrom hB hVr hV hJ hW hπ hcos
  · exact fun G _ hGV hGJ => isHomogeneousIdeal_extendFrom hB hG hVr hV hJ W hGV hGJ

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
