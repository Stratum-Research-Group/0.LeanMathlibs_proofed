import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterOfBase
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointToClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.BaseParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianFunctionOfAdjoin
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RestrictPointGauss
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValue
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterOfHenselianBase
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField ExistsLetterOfBaseIntegralConsts existsLetterOfBaseIntegralConsts
universe u
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint hiding isAdmissible_paramPoint paramPoint exists_transformedPoint_eq_mul_one_add
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.PointTransport

theorem existsLetterOfHenselianBase : ExistsLetterOfHenselianBase.{u} := by
  intro k K κ _ _ _ _ _ _ _ v v' hv hr n U₀ B A hG hA α₀ hα₀ hα
  classical
  let α : Fin n → groundIntegers k v' := fun i => ⟨α₀ i, hα₀ i⟩
  have hu1 : v' ((eval (fun j => groundToIntegers (α j)) U₀ : v'.integer) : K) = 1 := by
    rw [coe_eval_groundToIntegers]
    exact hα
  have hu0 : ((eval (fun j => groundToIntegers (α j)) U₀ : v'.integer) : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  let ui : v'.integer := ⟨((eval (fun j => groundToIntegers (α j)) U₀ : v'.integer) : K)⁻¹, by
    show v' _ ≤ 1
    rw [map_inv₀, hu1, inv_one]⟩
  have hui : ui * eval (fun j => groundToIntegers (α j)) U₀ = 1 := Subtype.ext (inv_mul_cancel₀ hu0)
  refine ⟨⟨fun P s => if h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
      (baseParameters (fun i => (α i : k)) (s 0)) then B.transportedPoint h else P, fun f hf0 => ?_⟩,
      fun P s h => dif_pos h⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_of_generatesByIntegral hG f
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf0 (zero_div b)
  obtain ⟨fa, hfa0, hfa⟩ := exists_transportedPoint_eq_mul_one_add hv hr B hG.1 hA α hα ui hui a ha ha0
  obtain ⟨fb, hfb0, hfb⟩ := exists_transportedPoint_eq_mul_one_add hv hr B hG.1 hA α hα ui hui b hb hb0
  have h1 : ValuationAtlases.IsHenselianFunctionWithResidue (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)
      (fun _ : MvPolynomial (Fin 1) v'.integer →+* OfResidueField κ => (1 : OfResidueField κ)) 1 :=
    ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_congr (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply 1) (fun π _ => (map_one π).symm)
  refine ⟨1, by simp, fun π => (1 + fa π) * (1 + fb π)⁻¹, ?_, fun P s hP hs => ?_⟩
  · have hm := ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_mul (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_add h1 hfa0)
      (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_inv (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_add h1 hfb0) (u := 1) (by simp))
    exact ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem hm (by simp)
  · have hP' : ∀ f, ‖P f‖ = v f := fun f => by rw [hv, ← hP f, coe_nnnorm]
    have hs0 : ‖s 0‖ ≤ 1 := hs 0
    have hadm := isAdmissible_baseParameters hv U₀ α hα hP' hs0
    change (if h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
      (baseParameters (fun i => (α i : k)) (s 0)) then B.transportedPoint h else P) (a / b) = _
    rw [dif_pos hadm, map_div₀, hfa P s hP' hs0, hfb P s hP' hs0, map_div₀, mul_div_mul_comm,
      div_eq_mul_inv (1 + _)]

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
