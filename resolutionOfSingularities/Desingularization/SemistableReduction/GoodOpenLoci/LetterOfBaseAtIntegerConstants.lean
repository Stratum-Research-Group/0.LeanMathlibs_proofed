import Desingularization.SemistableReduction.GoodOpenLoci.TransportedPointMulOneAdd
import Desingularization.SemistableReduction.GoodOpenLoci.PointwiseWordDefs
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.TransportedPoint Desingularization.SemistableReduction.EquivariantActions.IntegerParameterPullback

theorem existsLetterOfBaseAtIntegerConstants : ExistsLetterOfBaseAtIntegerConstants.{u} := by
  intro k K κ _ _ _ _ _ _ v v' hv hr hinf hft n U₀ B A hG hA α hα
  classical
  have hk := valuation_algebraMap_le_one_of_norm_eq hv B.adm.norm_Q
  have hu0 : ((eval α U₀ : v'.integer) : K) ≠ 0 := fun h => by
    rw [h, map_zero] at hα; exact zero_ne_one hα
  let ui : v'.integer := ⟨((eval α U₀ : v'.integer) : K)⁻¹, by
    show v' _ ≤ 1; rw [map_inv₀, hα, inv_one]⟩
  have hui : ui * eval α U₀ = 1 := Subtype.ext (inv_mul_cancel₀ hu0)
  refine ⟨⟨fun P s => if h : IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
      (integerParamsSnoc P α (s 0)) then B.transportedPoint h else P, fun f hf0 => ?_⟩, fun P s h => dif_pos h⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hG.2 f
  have ha0 : a ≠ 0 := by rintro rfl; exact hf0 (zero_div b)
  obtain ⟨fa, hfa0, hfa⟩ := exists_transportedPoint_eq_mul_one_add_of_mem_adjoin hv hr B hG.1 hA hk α hα ui hui a ha ha0
  obtain ⟨fb, hfb0, hfb⟩ := exists_transportedPoint_eq_mul_one_add_of_mem_adjoin hv hr B hG.1 hA hk α hα ui hui b hb hb0
  have h1 : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      (fun _ : MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ => (1 : Desingularization.AbsorbingWords.RealHahnSeries κ)) 1 :=
    Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply 1) (fun π _ => (map_one π).symm)
  refine ⟨1, by simp, fun π => (1 + fa π) * (1 + fb π)⁻¹, ?_, fun P s hP hs => ?_⟩
  · have := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add h1 hfa0)
      (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_inv (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add h1 hfb0) (u := 1) (by simp))
    exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem this (by simp)
  · have hP' : ∀ f, ‖P f‖ = v f := fun f => by rw [hv, ← hP f, coe_nnnorm]
    have hs0 : ‖s 0‖ ≤ 1 := hs 0
    have hadm := isAdmissible_integerParamsSnoc hv U₀ α hα hP' hs0
    change (if h : IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (integerParamsSnoc P α (s 0))
      then B.transportedPoint h else P) (a / b) = _
    rw [dif_pos hadm, map_div₀, hfa P s hP' hs0, hfb P s hP' hs0, map_div₀, mul_div_mul_comm,
      div_eq_mul_inv (1 + _)]

end Desingularization.SemistableReduction.EquivariantActions
