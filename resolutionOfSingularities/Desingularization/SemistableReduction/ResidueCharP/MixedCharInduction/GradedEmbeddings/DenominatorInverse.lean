import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleSubringInverses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValue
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

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField pointWithInverse
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext coeff_one_zero eval₂_restrictPoint_eq_evalAt isHenselianFunctionWithResidue_mul_denominator mem_denominatorIdeal_of_norm_lt_one pointWithInverse_mul_comp_mulDenominatorPullback pointWithInverse_X_none pointWithInverse_rename_some
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding residueFieldAdjoin paramsOfConst evalAt evalAt_apply exists_mul_coeff_zero_evalAt_eq norm_eq_one_of_le_one_of_coeff_zero_ne_zero
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_eq_of_norm_sub_lt_one coeff_zero_eq_zero_iff coeff_zero_mul norm_sub_lt_one_of_coeff_zero_eq
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField pointWithInverse
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext coeff_one_zero eval₂_restrictPoint_eq_evalAt isHenselianFunctionWithResidue_mul_denominator mem_denominatorIdeal_of_norm_lt_one pointWithInverse_mul_comp_mulDenominatorPullback pointWithInverse_X_none pointWithInverse_rename_some
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains.GaussPointContext hiding valuation_coeff_le_one_of_norm_evalAt_le_one evalAtBasePoint_rename_eq_evalAt exists_mul_sub_one_mem_denominatorIdeal inv_mem_admissibleSubring
variable (G : GaussPointData k κ v v' n)

theorem valuation_coeff_le_one_of_norm_evalAt_le_one (r : MvPolynomial (Fin n) K)
    (hr : ‖Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt G.P₀ (constParams G.α₀ G.t₀) (rename Fin.castSucc r)‖ ≤ 1) (m) : v' (r.coeff m) ≤ 1 := by
  have h1 := G.g₀.2 (rename Fin.castSucc r) (Finsupp.mapDomain Fin.castSucc m)
  rw [coeff_rename_mapDomain _ (Fin.castSucc_injective n), G.hP] at h1
  rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply] at hr
  exact_mod_cast h1.trans hr

theorem evalAtBase_rename_eq_evalAt (r : MvPolynomial (Fin n) v'.integer) :
    G.evalAtBase (rename Fin.castSucc r) =
      Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt G.P₀ (constParams G.α₀ G.t₀) (rename Fin.castSucc (MvPolynomial.map v'.integer.subtype r)) := by
  show eval₂ _ _ _ = _
  rw [eval₂_restrictPoint_eq_evalAt, map_rename]

theorem exists_inverse_mod_denominatorIdeal {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* OfResidueField κ) → OfResidueField κ} {a}
    (hg : ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (rename Fin.castSucc U₀)) g a) (hw1 : ‖g (G.gaussPoint U₀)‖ = 1)
    (hw0 : (g (G.gaussPoint U₀)).coeff 0 ∈ residueBound G.P₀ G.α₀) : ∃ p, G.IsAdmissibleDenominator p ∧
      ∃ u, u * mulDenominatorPullback (rename Fin.castSucc p) a - 1 ∈ denominatorIdeal v' (rename Fin.castSucc (U₀ * p)) := by
  set w := g (G.gaussPoint U₀) with hwdef
  have hwc : w.coeff 0 ≠ 0 := fun h0 => by
    have := (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff hw1.le).1 h0; rw [hw1] at this; exact lt_irrefl _ this
  obtain ⟨p, q, hpn, hqn, hp0, hpq⟩ := exists_coeff_zero_mul_eq_of_mem_sup_adjoin (t₀ := G.t₀) G.norm_basePoint_eq_valuation hw0 hwc
  obtain ⟨pV, rfl⟩ := exists_map_integer_eq_of_valuation_coeff_le_one p (G.valuation_coeff_le_one_of_norm_evalAt_le_one p hpn)
  obtain ⟨qV, rfl⟩ := exists_map_integer_eq_of_valuation_coeff_le_one q (G.valuation_coeff_le_one_of_norm_evalAt_le_one q hqn)
  simp only [← G.evalAtBase_rename_eq_evalAt] at hpn hqn hp0 hpq
  set P := G.evalAtBase (rename Fin.castSucc pV) with hPdef
  set Qv := G.evalAtBase (rename Fin.castSucc qV) with hQdef
  have hP1 : ‖P‖ = 1 := norm_eq_one_of_coeff_zero_ne_zero hpn hp0
  have hP0 : P ≠ 0 := by intro e; rw [e, norm_zero] at hP1; exact zero_ne_one hP1
  have hpAdm : G.IsAdmissibleDenominator pV := hP1
  refine ⟨pV, hpAdm, rename some (rename Fin.castSucc qV) * (X none * rename some (rename Fin.castSucc U₀)), ?_⟩
  refine mem_denominatorIdeal_of_norm_lt_one G.hP G.g₀ (G.isAdmissibleDenominator_mul h hpAdm) ?_
  have hcomp := pointWithInverse_comp_mulDenominatorPullback (v' := v') (rename Fin.castSucc U₀) (rename Fin.castSucc pV) G.P₀
    (constParams G.α₀ G.t₀) (G.evalAtBase_ne_zero hpAdm)
  have hphi : pointWithInverse v' (rename Fin.castSucc U₀ * rename Fin.castSucc pV) G.P₀ (constParams G.α₀ G.t₀)
      (mulDenominatorPullback (rename Fin.castSucc pV) a) = G.gaussPoint U₀ a := by
    rw [← RingHom.comp_apply, hcomp]
  have hU0 := G.evalAtBase_ne_zero h
  rw [map_mul (rename Fin.castSucc)]
  simp only [map_sub, map_mul, pointWithInverse_rename_some, pointWithInverse_X_none, map_one, hphi, eval₂_mul]
  have e1 : G.evalAtBase (rename Fin.castSucc qV) * ((G.evalAtBase (rename Fin.castSucc U₀) * P)⁻¹ *
      G.evalAtBase (rename Fin.castSucc U₀)) = Qv * P⁻¹ := by
    rw [mul_inv, mul_comm (G.evalAtBase (rename Fin.castSucc U₀))⁻¹, mul_assoc, inv_mul_cancel₀ hU0, mul_one]
  rw [e1]
  have hπa : ‖G.gaussPoint U₀ a‖ ≤ 1 := (G.isAdmissiblePoint_gaussPoint h).1 a
  have hwa : w.coeff 0 = (G.gaussPoint U₀ a).coeff 0 := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one (ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissiblePoint_gaussPoint h)).1
  have hPi : ‖P⁻¹‖ = 1 := by rw [norm_inv, hP1, inv_one]
  have hPc : (P⁻¹).coeff 0 * P.coeff 0 = 1 := by
    rw [← Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hPi.le hP1.le, inv_mul_cancel₀ hP0, coeff_zero_one]
  have hQP : ‖Qv * P⁻¹‖ ≤ 1 := by rw [norm_mul, hPi, mul_one]; exact hqn
  have hx : ‖Qv * P⁻¹ * G.gaussPoint U₀ a‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ hQP (norm_nonneg _) hπa
  refine Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.norm_sub_lt_one_of_coeff_zero_eq hx norm_one.le ?_
  rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hQP hπa, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hqn hPi.le, coeff_zero_one, ← hwa]
  calc Qv.coeff 0 * (P⁻¹).coeff 0 * w.coeff 0 = (P⁻¹).coeff 0 * (w.coeff 0 * Qv.coeff 0) := by ring
    _ = 1 := by rw [hpq, hPc]

theorem inv_mem {x : OfResidueField κ} (hx : x ∈ G.admissibleSubring) (h1 : ‖x‖ = 1) (h0 : x.coeff 0 ∈ residueBound G.P₀ G.α₀) :
    x⁻¹ ∈ G.admissibleSubring := by
  obtain ⟨U₀, hU, g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨p, hp, u, hu⟩ := G.exists_inverse_mod_denominatorIdeal hU hg h1 h0
  have hm := isHenselianFunctionWithResidue_mul_denominator (rename Fin.castSucc U₀) (rename Fin.castSucc p) hg
  rw [← map_mul] at hm
  have hi := ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_inv hm hu
  refine ⟨U₀ * p, G.isAdmissibleDenominator_mul hU hp, _, ⟨u, hi⟩, ?_⟩
  show (g (G.gaussPoint U₀))⁻¹ = (g ((pointWithInverse v' (rename Fin.castSucc (U₀ * p)) G.P₀ (constParams G.α₀ G.t₀)).comp
    (mulDenominatorPullback (rename Fin.castSucc p))))⁻¹
  rw [map_mul (rename Fin.castSucc), pointWithInverse_comp_mulDenominatorPullback _ _ _ _ (G.evalAtBase_ne_zero hp)]

end GaussPointData
end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
