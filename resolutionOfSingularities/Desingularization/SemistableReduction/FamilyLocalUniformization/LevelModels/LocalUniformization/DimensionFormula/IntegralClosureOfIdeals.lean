import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartAlgebraHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousValuationCharacters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
universe u

theorem integralClosureOfIdealProperties_of_normalizationIsFG {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hR : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk)
    (hΛ : ∀ n : ℕ, ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties vk where
  val := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.mem_integralClosureIdeal_iff hB
  val_dom := fun hR => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.mem_integralClosureIdeal_iff_forall_dominates hB hR
  span := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.span_integralClosureIdeal_eq_and_idem hB
  mono := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.integralClosureIdeal_mono hB
  mul := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.mul_mem_integralClosureIdeal_mul hB
  pow := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.pow_mem_integralClosureIdeal_pow_iff hB
  princ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.integralClosureIdeal_singleton_of_isNormal hB
  sub := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.integralClosureIdeal_subset_radical hB
  loc := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.family_integralClosureIdeal_eq_span_of_isLocalizationOf hB
  idl := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.family_isCoherentIdealSheaf_integralClosureIdeal hB hR hΛ
  norm := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties.family_toFun_le_of_mem_integralClosureIdeal

theorem normalizationIsFG_of_normalizationFinite {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk :=
  fun _ _ _ _ h1 h2 => (hN h1 h2).1.1

theorem integralClosureOfIdealProperties_of_isAlgClosed (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [IsAlgClosed k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartAlgebraHypotheses vk) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties vk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.integralClosureOfIdealProperties_of_normalizationIsFG hB (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.normalizationIsFG_of_normalizationFinite hO.normFin) fun n => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CharacterValuations.exists_fin_valuation_eq_one_sub_valuation_eq_one n

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra
