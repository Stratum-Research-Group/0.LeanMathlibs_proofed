import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ClassMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one IsAttachedSystem CoeffsInBaseField CoeffsInBaseField.isGaussPoint_of_algebraicIndependent CoeffsInBaseField.coeff_zero_eq_of_hasSameLeadingTerms GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible WordBaseData isAdmissible_comp paramsOfConst paramsOfConst_castSucc paramsOfConst_last evalAt evalAt_apply norm_paramsOfConst_le_one norm_eq_one_of_le_one_of_coeff_zero_ne_zero representative representative_mem pointClass_representative
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_eval₂ comp_mem_pointsOverValuation norm_sub_lt_one_of_coeff_zero_eq smul_pointClass exists_eq_pointClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k₀ : Type*} [Field k₀] {k K κ : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ}

noncomputable def representative (y : PointClass k κ v) : K →ₐ[k] OfResidueField κ := (exists_eq_toPointClass y).choose

theorem representative_mem_pointsOver (y : PointClass k κ v) : representative y ∈ pointsOver k κ v := (exists_eq_toPointClass y).choose_spec.choose

theorem toPointClass_representative (y : PointClass k κ v) : toPointClass (representative y) (representative_mem_pointsOver y) = y :=
  (exists_eq_toPointClass y).choose_spec.choose_spec.symm

end

section
variable {k₀ : Type*} [Field k₀] {k K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsMoveSystemOfFamilies T S) (St : WordSetup S R sh)

namespace WordSetup
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one IsAttachedSystem CoeffsInBaseField CoeffsInBaseField.isGaussPoint_of_algebraicIndependent CoeffsInBaseField.coeff_zero_eq_of_hasSameLeadingTerms GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible WordBaseData isAdmissible_comp paramsOfConst paramsOfConst_castSucc paramsOfConst_last evalAt evalAt_apply norm_paramsOfConst_le_one norm_eq_one_of_le_one_of_coeff_zero_ne_zero representative representative_mem pointClass_representative
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure.WordBaseData hiding classMap classMap_eq_of_norm_sub_paramsOfConst_le classMap_eq_transformedPoint_representative classMap_smul classMap_of_aeval_eq_zero denominator isAdmissible_paramsOfConst aeval_reducedDenominator aeval_reducedDenominator_eq_coeff_zero_evalAt aeval_reducedDenominator_smul coeff_zero_evalAt_denominator coeff_baseDenominator_le_one evalAt_denominator coeff_zero_representative_mem_residueField norm_evalAt_denominator_le_one norm_isometry_C_sub_C_residueAction_lt_one reducedDenominator pointClass_congr

noncomputable abbrev denominator : MvPolynomial (Fin (M * N + 1)) K := rename Fin.castSucc St.Ũ

theorem abs_coeff_baseDenominator_le_one (m : Fin (M * N) →₀ ℕ) : v (St.Ũ.coeff m) ≤ 1 := by
  have hg : IsGaussPoint St.B.P₀ fun i => TeichmullerSeries.teichmullerHom (St.α₀ i) := by
    refine CompatibleResidueGround.isGaussPoint_of_algebraicIndependent (fun i => TeichmullerSeries.norm_teichmullerHom_le_one _) ?_
    have := (St.gen.comp Fin.castSucc (Fin.castSucc_injective _))
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ Fin.castSucc) =
        fun i => (TeichmullerSeries.teichmullerHom (St.α₀ i)).coeff 0 := by
      funext i; simp
    rw [e] at this
    exact (isGeneric_intermediateField_iff_algebraicIndependent (hT.residueFieldOfPoint St.B.P₀)).1 this
  have h1 := hg.2 St.Ũ m
  have h2 : eval₂ (St.B.P₀ : K →+* OfResidueField κ) (fun i => TeichmullerSeries.teichmullerHom (St.α₀ i)) St.Ũ =
      evalAt St.B.P₀ St.B.c₀ St.denominator := by
    rw [evalAt_apply, eval₂_rename, St.hc₀]
    congr 1
    funext i; exact (constParams_castSucc _ _ i).symm
  rw [h2, St.B.adm.norm_U, St.hP₀] at h1
  exact h1

theorem evalAt_denominator (Q : K →ₐ[k] OfResidueField κ) (α : Fin (M * N) → κ) (s : κ) :
    evalAt Q (constParams α s) St.denominator = eval₂ (Q : K →+* OfResidueField κ) (fun i => TeichmullerSeries.teichmullerHom (α i)) St.Ũ := by
  rw [evalAt_apply, eval₂_rename]
  congr 1
  funext i; exact constParams_castSucc _ _ i

theorem coeff_zero_evalAt_denominator {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v) (α : Fin (M * N) → κ) (s : κ) :
    (evalAt Q (constParams α s) St.denominator).coeff 0 =
      ∑ m ∈ St.Ũ.support, (Q (St.Ũ.coeff m)).coeff 0 * ∏ i, α i ^ m i := by
  rw [St.evalAt_denominator, coeff_zero_eval₂_of_norm_le_one (fun i => TeichmullerSeries.norm_teichmullerHom_le_one _) (fun m => (hQ _).trans_le (St.abs_coeff_baseDenominator_le_one m))]
  simp only [TeichmullerSeries.coeff_teichmullerHom_zero]

theorem norm_evalAt_denominator_le_one {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v) (α : Fin (M * N) → κ) (s : κ) :
    ‖evalAt Q (constParams α s) St.denominator‖ ≤ 1 := by
  rw [St.evalAt_denominator]
  exact norm_eval₂_le (fun i => TeichmullerSeries.norm_teichmullerHom_le_one _) zero_le_one
    fun m => (hQ _).trans_le (St.abs_coeff_baseDenominator_le_one m)

include hc in
theorem coeff_zero_representative_mem_residueField (y : PointClass k κ v) (m : Fin (M * N) →₀ ℕ) :
    ((representative y) (St.Ũ.coeff m)).coeff 0 ∈ S.L (S.xi y) := by
  have h := hc.2.1 (representative y) (representative_mem_pointsOver y)
  rw [toPointClass_representative] at h
  change _ ∈ (S.L (S.xi y) : Set κ)
  rw [h]
  exact ⟨_, (representative_mem_pointsOver y _).trans_le (St.abs_coeff_baseDenominator_le_one m), rfl⟩

noncomputable def reducedDenominator (y : PointClass k κ v) : MvPolynomial (Fin (M * N)) (S.L (S.xi y)) :=
  ∑ m ∈ St.Ũ.support, monomial m ⟨_, St.coeff_zero_representative_mem_residueField hc y m⟩

theorem aeval_reducedDenominator (y : PointClass k κ v) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc y) = ∑ m ∈ St.Ũ.support, ((representative y) (St.Ũ.coeff m)).coeff 0 * ∏ i, α i ^ m i :=
  CoeffsInBaseField.aeval_sum_monomial α _ _

theorem aeval_reducedDenominator_eq_coeff_zero (y : PointClass k κ v) {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v)
    (hy : S.xi (toPointClass Q hQ) = S.xi y) (α : Fin (M * N) → κ) (s : κ) :
    aeval α (St.reducedDenominator hc y) = (evalAt Q (constParams α s) St.denominator).coeff 0 := by
  rw [St.aeval_reducedDenominator, St.coeff_zero_evalAt_denominator hQ]
  have hsg : HasSameLeadingTerms (representative y) Q := by
    have h1 := hy
    rw [← toPointClass_representative y, hc.1, hc.1] at h1
    exact (Quotient.exact h1).symm
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [CompatibleResidueGround.coeff_zero_eq_of_hasSameLeadingTerms hsg ((representative_mem_pointsOver y _).trans_le (St.abs_coeff_baseDenominator_le_one m))]

theorem isAdmissible_constParams {y : PointClass k κ v} {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v)
    (hy : S.xi (toPointClass Q hQ) = S.xi y) {α : Fin (M * N) → κ} (s : κ) (h : aeval α (St.reducedDenominator hc y) ≠ 0) :
    IsAdmissible v St.denominator Q (constParams α s) := by
  refine ⟨fun f => hQ f, norm_constParams_le_one α s, norm_eq_one_of_coeff_zero_ne_zero (St.norm_evalAt_denominator_le_one hQ α s) ?_⟩
  rwa [← St.aeval_reducedDenominator_eq_coeff_zero hc y hQ hy α s]

open Classical in
noncomputable def classMap (α : Fin (M * N) → κ) (s : κ) (y : PointClass k κ v) : PointClass k κ v :=
  if h : aeval α (St.reducedDenominator hc y) ≠ 0 then
    toPointClass (St.B.transportedPoint (St.isAdmissible_constParams hc (representative_mem_pointsOver y) (by rw [toPointClass_representative]) s h))
      (fun f => St.B.norm_transportedPoint _ f)
  else y

theorem classMap_of_reducedDenominator_ne_zero {α : Fin (M * N) → κ} {y : PointClass k κ v} (h : aeval α (St.reducedDenominator hc y) ≠ 0) (s : κ) :
    St.classMap hc α s y = toPointClass (St.B.transportedPoint (St.isAdmissible_constParams hc (representative_mem_pointsOver y) (by rw [toPointClass_representative]) s h))
      (fun f => St.B.norm_transportedPoint _ f) := dif_pos h

theorem classMap_of_reducedDenominator_eq_zero {α : Fin (M * N) → κ} {y : PointClass k κ v} (h : aeval α (St.reducedDenominator hc y) = 0) (s : κ) :
    St.classMap hc α s y = y := dif_neg (not_not.2 h)

theorem classMap_eq_toPointClass_of_near {y : PointClass k κ v} {α : Fin (M * N) → κ} {s : κ} (h : aeval α (St.reducedDenominator hc y) ≠ 0)
    {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v) (hy : toPointClass Q hQ = y) {c : Fin (M * N + 1) → OfResidueField κ}
    (ha : IsAdmissible v St.denominator Q c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hcθ : ∀ i, ‖c i - constParams α s i‖ ≤ θ) :
    St.classMap hc α s y = toPointClass (St.B.transportedPoint ha) (fun f => St.B.norm_transportedPoint _ f) := by
  rw [St.classMap_of_reducedDenominator_ne_zero hc h]
  have hnear : IsNear (representative y) Q := by
    have : toNearQuotient (representative y) = toNearQuotient Q := by
      have e := congrArg Subtype.val ((toPointClass_representative y).trans hy.symm)
      exact e
    exact toNearQuotient_eq_iff.1 this
  obtain ⟨θ', hθ', hQθ⟩ := hnear
  apply Subtype.ext
  change toNearQuotient _ = toNearQuotient _
  rw [toNearQuotient_eq_iff]
  refine ⟨max θ θ', max_lt hθ hθ', fun f => ?_⟩
  have := St.B.norm_transportedPoint_sub_le ha (St.isAdmissible_constParams hc (representative_mem_pointsOver y) (by rw [toPointClass_representative]) s h) (le_max_of_le_left hθ0)
    (fun f => by
      refine (hQθ f).trans ?_
      rw [representative_mem_pointsOver y f]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (v.nonneg f))
    (fun i => (hcθ i).trans (le_max_left _ _)) f
  exact this

theorem toPointClass_congr {Q Q' : K →ₐ[k] OfResidueField κ} (e : Q = Q') (hQ : Q ∈ pointsOver k κ v) (hQ' : Q' ∈ pointsOver k κ v) :
    toPointClass Q hQ = toPointClass Q' hQ' := by subst e; rfl

include hc in
theorem aeval_reducedDenominator_smul (g : isometries k (OfResidueField κ)) (y : PointClass k κ v) (α : Fin (M * N) → κ) :
    aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y)) = S.res g (aeval α (St.reducedDenominator hc y)) := by
  have hQ' := comp_mem_pointsOver g (representative_mem_pointsOver y)
  have hy' : toPointClass _ hQ' = g • y := by rw [← smul_toPointClass g (representative_mem_pointsOver y), toPointClass_representative]
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc (g • y) hQ' (by rw [hy']) _ 0,
    St.aeval_reducedDenominator_eq_coeff_zero hc y (representative_mem_pointsOver y) (by rw [toPointClass_representative]) _ 0, St.coeff_zero_evalAt_denominator hQ', St.coeff_zero_evalAt_denominator (representative_mem_pointsOver y),
    map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact (hc.2.2.2.1 g _ ((representative_mem_pointsOver y _).trans_le (St.abs_coeff_baseDenominator_le_one m))).symm
  · simp only [map_pow]

theorem norm_isometry_teichmuller_sub_lt_one (hc : IsMoveSystemOfFamilies T S) (g : isometries k (OfResidueField κ)) (a : κ) :
    ‖(g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (TeichmullerSeries.teichmullerHom a) - TeichmullerSeries.teichmullerHom (S.res g a)‖ < 1 := by
  refine Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.norm_sub_lt_one_of_coeff_zero_eq ((isometries.norm_apply g _).trans_le (TeichmullerSeries.norm_teichmullerHom_le_one a)) (TeichmullerSeries.norm_teichmullerHom_le_one _) ?_
  rw [TeichmullerSeries.coeff_teichmullerHom_zero, ← hc.2.2.2.1 g _ (TeichmullerSeries.norm_teichmullerHom_le_one a), TeichmullerSeries.coeff_teichmullerHom_zero]

theorem classMap_smul (g : isometries k (OfResidueField κ)) (y : PointClass k κ v) (α : Fin (M * N) → κ) (s : κ)
    (h : aeval α (St.reducedDenominator hc y) ≠ 0) :
    St.classMap hc (fun i => S.res g (α i)) (S.res g s) (g • y) = g • St.classMap hc α s y := by
  have h' : aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y)) ≠ 0 := by
    rw [St.aeval_reducedDenominator_smul hc]; exact (map_ne_zero _).2 h
  have ha := St.isAdmissible_constParams hc (representative_mem_pointsOver y) (by rw [toPointClass_representative]) s h
  have ha' := isAdmissible_comp_isometry (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (isometries.norm_apply g) ha
  have hQ' := comp_mem_pointsOver g (representative_mem_pointsOver y)
  have hy' : toPointClass _ hQ' = g • y := by rw [← smul_toPointClass g (representative_mem_pointsOver y), toPointClass_representative]
  have hbound : ∀ i, ‖(g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (constParams α s i) - constParams (fun i => S.res g (α i)) (S.res g s) i‖ < 1 :=
    fun i => by
      induction i using Fin.lastCases with
      | last => rw [constParams_last, constParams_last]; exact norm_isometry_teichmuller_sub_lt_one hc g s
      | cast i => rw [constParams_castSucc, constParams_castSucc]; exact norm_isometry_teichmuller_sub_lt_one hc g (α i)
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i =>
    ‖(g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (constParams α s i) - constParams (fun i => S.res g (α i)) (S.res g s) i‖
  rw [St.classMap_eq_toPointClass_of_near hc h' hQ' hy' ha' (norm_nonneg _) (hbound i₁) hi₁, St.classMap_of_reducedDenominator_ne_zero hc h]
  apply Subtype.ext
  change toNearQuotient (St.B.transportedPoint ha') = g • toNearQuotient (St.B.transportedPoint ha)
  rw [smul_toNearQuotient, St.B.comp_transportedPoint ha _ (isometries.norm_apply g)]

end WordSetup
end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
