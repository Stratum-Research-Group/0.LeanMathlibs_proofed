import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EndPointEvaluation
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EndPoint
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField EvalOnClosure.BaseData EvalOnClosure.BaseData.transformedPoint_admissible CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding evalOnClosure_mem_admissibleSubring evalOnClosure_transformedPoint evalOnClosure_evalAtEndPoint targetPoint_mem_admissibleSubring transformedPoint_congr isAdmissible_targetPoint transformedPoint_withEndPoint_eq_basePoint_of_isometry evalAtEndPoint coe_evalAtEndPoint transformedPoint_withEndPoint_transformedPoint awayLift_targetPoint_mem_admissibleSubring withEndPoint
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible evalOnClosure evalOnClosure_point evalOnClosure_param continuous_evalOnClosure evalOnClosure_awayLift isAdmissible_comp evalAt evalAt_C evalAt_X awayLift awayLift_mul_pow awayLift_unique point_apply_mem_rangeClosure param_mem_rangeClosure
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Algebra k K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

noncomputable def evalToClosure (B : ClosureEvaluation.BaseData k κ v U) : MvPolynomial (Fin N) K →+* B.closure :=
  eval₂Hom ((B.W₀ : K →+* OfResidueField κ).codRestrict B.closure (endPoint_mem_closure B)) fun i => ⟨B.c₀ i, param_mem_rangeClosure_localizationLift B.adm i⟩

theorem coe_evalToClosure (B : ClosureEvaluation.BaseData k κ v U) (q : MvPolynomial (Fin N) K) :
    (evalToClosure B q : OfResidueField κ) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt B.W₀ B.c₀ q := by
  have hcomp : B.closure.subtype.comp (evalToClosure B) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt B.W₀ B.c₀ :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalToClosure, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_C]; rfl)
      (fun i => by simp only [evalToClosure, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_X]; rfl)
  exact DFunLike.congr_fun hcomp q

theorem evalOnClosure_evalToClosure (B : ClosureEvaluation.BaseData k κ v U) {Q : K →ₐ[k] OfResidueField κ} {c : Fin N → OfResidueField κ}
    (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q c) (q : MvPolynomial (Fin N) K) :
    Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h (evalToClosure B q) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt (B.transportedPoint h) c q := by
  have hcomp : (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h).comp (evalToClosure B) = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt (B.transportedPoint h) c :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalToClosure, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_C]
        rw [B.transportedPoint_of_mem_comapClosure h a (endPoint_mem_closure B a)]; rfl)
      (fun i => by
        simp only [evalToClosure, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_X]
        exact evalOnClosure_apply_params B.adm B.gauss h i)
  exact DFunLike.congr_fun hcomp q

theorem evalOnClosure_transportedPoint (B : ClosureEvaluation.BaseData k κ v U) {Q : K →ₐ[k] OfResidueField κ} {c : Fin N → OfResidueField κ}
    (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q c) (h' : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U (B.transportedPoint h) c) (x : B.closure) :
    Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h' x = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h ⟨_, evalOnClosure_endPoint_mem_closure B x⟩ := by
  refine rangeClosure_induction (p := fun x => Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h' x = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h ⟨_, evalOnClosure_endPoint_mem_closure B x⟩)
    (isClosed_eq (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.continuous_evalOnClosure _ _ h') ((Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.continuous_evalOnClosure _ _ h).comp
      ((Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.continuous_evalOnClosure _ _ (isAdmissible_endPoint B)).subtype_mk _))) (fun r => ?_) x
  rw [evalOnClosure_localizationLift]
  have hval : ∀ y : B.closure, (y : OfResidueField κ) = localizationLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r →
      Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h y = localizationLift U (B.transportedPoint h) c h'.evalAt_ne_zero r := fun y hy => by
    have key : ∀ (r' : Localization.Away U),
        Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h ⟨_, localizationLift_endPoint_mem_closure B r'⟩ = localizationLift U (B.transportedPoint h) c h'.evalAt_ne_zero r' := fun r' =>
      localizationLift_unique U (φ := fun r' => Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h ⟨_, localizationLift_endPoint_mem_closure B r'⟩) (fun r' p n e => by
        have e1 : (⟨_, localizationLift_endPoint_mem_closure B r'⟩ : B.closure) * evalToClosure B U ^ n = evalToClosure B p := Subtype.ext (by
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, coe_evalToClosure]
          exact localizationLift_mul_pow U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero e)
        have e2 := congrArg (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h) e1
        rw [map_mul, map_pow, evalOnClosure_evalToClosure, evalOnClosure_evalToClosure] at e2
        exact e2) r'
    rw [← key r]; congr 1; exact Subtype.ext hy
  exact (hval _ (evalOnClosure_localizationLift B.adm B.gauss (isAdmissible_endPoint B) r)).symm

theorem transportedPoint_withEndPoint_transportedPoint (B : ClosureEvaluation.BaseData k κ v U) (W : K →ₐ[k] OfResidueField κ) (sg : HasSameLeadingTerms B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ rangeClosure (localizationLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ rangeClosure (localizationLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (hback : (withEndPoint B W sg frac).transportedPoint (isAdmissible_endPoint B) = B.P₀) {Q : K →ₐ[k] OfResidueField κ} {c : Fin N → OfResidueField κ}
    (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q c) (h' : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U (B.transportedPoint h) c) : (withEndPoint B W sg frac).transportedPoint h' = Q := by
  refine AlgHom.ext fun z => ?_
  have e1 := (withEndPoint B W sg frac).transportedPoint_of_mem_comapClosure h' z (endPoint_mem_closure (withEndPoint B W sg frac) z)
  have e2 := (withEndPoint B W sg frac).transportedPoint_of_mem_comapClosure (isAdmissible_endPoint B) z (endPoint_mem_closure (withEndPoint B W sg frac) z)
  rw [hback] at e2
  rw [e1]
  change Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure B.adm B.gauss h' ⟨W z, _⟩ = Q z
  rw [evalOnClosure_transportedPoint B h h']
  have e3 : (⟨_, evalOnClosure_endPoint_mem_closure B ⟨W z, endPoint_mem_closure (withEndPoint B W sg frac) z⟩⟩ : B.closure) = ⟨B.P₀ z, apply_mem_rangeClosure_localizationLift B.adm z⟩ :=
    Subtype.ext e2.symm
  rw [e3, evalOnClosure_apply_point]

theorem transportedPoint_eq_basePoint_of_isometry (B : ClosureEvaluation.BaseData k κ v U) (W : K →ₐ[k] OfResidueField κ) (sg : HasSameLeadingTerms B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ rangeClosure (localizationLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ rangeClosure (localizationLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (γ : OfResidueField κ ≃ₐ[k] OfResidueField κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (hc : ∀ i, γ (B.c₀ i) = B.c₀ i)
    (hP : (γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp B.P₀ = B.W₀) (hW : (γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp W = B.P₀) :
    (withEndPoint B W sg frac).transportedPoint (isAdmissible_endPoint B) = B.P₀ ∧ B.transportedPoint (isAdmissible_endPoint (withEndPoint B W sg frac)) = B.P₀ := by
  have hγi : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by
    rw [← hγ (γ.symm x), AlgEquiv.apply_symm_apply]
  have hci : ∀ i, γ.symm (B.c₀ i) = B.c₀ i := fun i => by
    conv_lhs => rw [← hc i]
    exact γ.symm_apply_apply _
  have hPi : (γ.symm : OfResidueField κ →ₐ[k] OfResidueField κ).comp B.W₀ = B.P₀ := by
    rw [← hP]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  have hWi : (γ.symm : OfResidueField κ →ₐ[k] OfResidueField κ).comp B.P₀ = W := by
    rw [← hW]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  constructor
  · have h1 := (withEndPoint B W sg frac).comp_transportedPoint (withEndPoint B W sg frac).adm γ hγ
    rw [ClosureEvaluation.BaseData.transportedPoint_basePoint] at h1
    change (γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp W = _ at h1
    rw [hW] at h1
    have h2 : (withEndPoint B W sg frac).transportedPoint (isAdmissible_endPoint B) =
        (withEndPoint B W sg frac).transportedPoint (isAdmissible_comp_isometry γ hγ (withEndPoint B W sg frac).adm) :=
      transportedPoint_congr (withEndPoint B W sg frac) hP.symm (funext hc).symm _ _
    exact h2.trans h1.symm
  · have h1 := B.comp_transportedPoint B.adm γ.symm hγi
    rw [ClosureEvaluation.BaseData.transportedPoint_basePoint, hPi] at h1
    have h2 : B.transportedPoint (isAdmissible_endPoint (withEndPoint B W sg frac)) = B.transportedPoint (isAdmissible_comp_isometry γ.symm hγi B.adm) :=
      transportedPoint_congr B hWi.symm (funext hci).symm _ _
    exact h2.trans h1.symm

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
