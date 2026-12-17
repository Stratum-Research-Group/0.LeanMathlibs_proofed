import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TargetPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.DenominatorInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselSolutionMembership
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueBoundedSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdmissibleOnIntegers
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveChain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterWeight
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveChainOfLegalShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SameLeadingTerms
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField EvalOnClosure.BaseData CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding evalOnClosure_mem_admissibleSubring targetPoint_mem_admissibleSubring away_ne_zero transformedPoint_congr isAdmissible_targetPoint evalAt_targetPoint_mem_admissibleSubring norm_eval₂_sub_lt_of_hasSameLeadingTerms awayLift_targetPoint_mem_admissibleSubring withEndPoint
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible evalOnClosure evalAt evalAt_apply awayLift awayLift_mul_pow point_apply_mem_rangeClosure param_mem_rangeClosure mem_rangeClosure_of_mul_pow_eq
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Algebra k K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

def withEndPoint (B : ClosureEvaluation.BaseData k κ v U) (W : K →ₐ[k] OfResidueField κ) (sg : HasSameLeadingTerms B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ rangeClosure (localizationLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ rangeClosure (localizationLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b) : ClosureEvaluation.BaseData k κ v U :=
  { B with W₀ := W, sg := sg, frac := frac }

theorem transportedPoint_congr (B : ClosureEvaluation.BaseData k κ v U) {Q₁ Q₂ : K →ₐ[k] OfResidueField κ} {c₁ c₂ : Fin N → OfResidueField κ} (hQ : Q₁ = Q₂)
    (hc : c₁ = c₂) (h₁ : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q₁ c₁) (h₂ : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q₂ c₂) : B.transportedPoint h₁ = B.transportedPoint h₂ := by
  subst hQ hc; rfl

theorem denominator_ne_zero (B : ClosureEvaluation.BaseData k κ v U) : U ≠ 0 := by
  intro h
  have h1 : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt B.P₀ B.c₀ U = 0 := by
    have : ∀ V : MvPolynomial (Fin N) K, V = 0 → Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt B.P₀ B.c₀ V = 0 := fun V hV => by
      rw [hV, map_zero]
    exact this U h
  exact B.adm.evalAt_ne_zero h1

theorem endPoint_mem_closure (B : ClosureEvaluation.BaseData k κ v U) (z : K) : B.W₀ z ∈ B.closure := by
  have hinv : ∀ b, B.W₀ b ∈ B.closure → B.W₀ b⁻¹ ∈ B.closure := fun b hb => by
    by_cases b0 : b = 0
    · rw [b0, inv_zero, map_zero]; exact B.closure.zero_mem
    have hP0 : B.P₀ b ≠ 0 := (map_ne_zero _).2 b0
    have hW0 : B.W₀ b ≠ 0 := (map_ne_zero _).2 b0
    have hx : B.W₀ b * B.P₀ b⁻¹ ∈ B.closure := B.closure.mul_mem hb (apply_mem_rangeClosure_localizationLift B.adm _)
    have h1 : ‖1 - B.W₀ b * B.P₀ b⁻¹‖ < 1 := by
      have e : 1 - B.W₀ b * B.P₀ b⁻¹ = (B.P₀ b - B.W₀ b) * (B.P₀ b)⁻¹ := by
        rw [map_inv₀]; field_simp
      rw [e, norm_mul, norm_inv, norm_sub_rev, ← div_eq_mul_inv,
        div_lt_one (norm_pos_iff.2 hP0)]
      exact B.sg b b0
    have hxi := inv_mem_of_isClosed_of_norm_one_sub_lt_one (isClosed_rangeClosure _) hx h1
    have e2 : B.W₀ b⁻¹ = B.P₀ b⁻¹ * (B.W₀ b * B.P₀ b⁻¹)⁻¹ := by
      simp only [map_inv₀]; field_simp
    rw [e2]; exact B.closure.mul_mem (apply_mem_rangeClosure_localizationLift B.adm _) hxi
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [div_eq_mul_inv, map_mul]; exact B.closure.mul_mem ha (hinv b hb)

theorem isAdmissible_endPoint (B : ClosureEvaluation.BaseData k κ v U) : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U B.W₀ B.c₀ := by
  refine ⟨fun f => (B.sg.norm_eq f).trans (B.adm.norm_Q f), B.adm.norm_c, ?_⟩
  have hU0 : U ≠ 0 := denominator_ne_zero B
  have := norm_sub_eval₂_lt_of_hasSameLeadingTerms B.gauss B.sg hU0
  rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply, ← B.adm.norm_U, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply]
  exact norm_eq_of_norm_sub_lt this

theorem evalAt_endPoint_mem_closure (B : ClosureEvaluation.BaseData k κ v U) (q : MvPolynomial (Fin N) K) : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt B.W₀ B.c₀ q ∈ B.closure := by
  rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply]
  exact MvPolynomial.eval₂_mem (s := B.closure) (fun i _ => endPoint_mem_closure B _) fun i => param_mem_rangeClosure_localizationLift B.adm i

theorem localizationLift_endPoint_mem_closure (B : ClosureEvaluation.BaseData k κ v U) (r : Localization.Away U) :
    localizationLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r ∈ B.closure := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := localizationLift_mul_pow U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero e
  have hU0 : U ≠ 0 := denominator_ne_zero B
  have hd := norm_sub_eval₂_lt_of_hasSameLeadingTerms B.gauss B.sg hU0
  rw [← Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply, ← Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply, B.adm.norm_U] at hd
  have hi : (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt B.P₀ B.c₀ U)⁻¹ ∈ B.closure :=
    mem_rangeClosure_of_mul_pow_eq_evalAt B.P₀ B.c₀ B.adm.evalAt_ne_zero 1 1 (by rw [pow_one, map_one, inv_mul_cancel₀ B.adm.evalAt_ne_zero])
  have hwi := GenericTuple.inv_mem_of_norm_sub_lt B.closure (isClosed_rangeClosure _) (evalAt_endPoint_mem_closure B U) hi B.adm.norm_U hd
  have e2 : localizationLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt B.W₀ B.c₀ p * (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt B.W₀ B.c₀ U)⁻¹ ^ n := by
    rw [inv_pow, ← h1, mul_inv_cancel_right₀ (pow_ne_zero _ (isAdmissible_endPoint B).evalAt_ne_zero)]
  rw [e2]; exact B.closure.mul_mem (evalAt_endPoint_mem_closure B p) (B.closure.pow_mem hwi n)

theorem evalOnClosure_endPoint_mem_closure (B : ClosureEvaluation.BaseData k κ v U) (x : B.closure) : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss (isAdmissible_endPoint B) x ∈ B.closure :=
  extendToClosure_mem (isClosed_rangeClosure _) _ (localizationLift_endPoint_mem_closure B) x

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
