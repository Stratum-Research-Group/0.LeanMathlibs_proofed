import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureOfIdeals
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartAlgebraHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealFiniteSpan
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealCoherent
noncomputable section

namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdeal

universe u

theorem integralClosureProperties_of_normalizationIsFG {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (hR : Desingularization.SemistableReduction.FiniteNormalization.NormalizationIsFG vk (RatFunc K))
    (hΛ : ∀ n : ℕ, ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K where
  val := mem_integralClosureIdeal_iff hB
  val_dom := fun hR => mem_integralClosureIdeal_iff_forall_dominates hB hR
  span := span_integralClosureIdeal_eq_and_idem hB
  mono := integralClosureIdeal_mono hB
  mul := mul_mem_integralClosureIdeal_mul hB
  pow := pow_mem_integralClosureIdeal_pow_iff hB
  princ := integralClosureIdeal_singleton_of_isNormal hB
  sub := integralClosureIdeal_subset_radical hB
  loc := integralClosureIdeal_eq_span_of_isLocalizationOf hB
  idl := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdeal.isCoherentIdealSheaf_integralClosureIdeal hB hR hΛ
  norm := toFun_le_of_mem_integralClosureIdeal

theorem normalizationIsFG_of_normalizationFinite {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) : Desingularization.SemistableReduction.FiniteNormalization.NormalizationIsFG vk K :=
  fun _ h1 h2 => (hN h1 h2).1.1

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
