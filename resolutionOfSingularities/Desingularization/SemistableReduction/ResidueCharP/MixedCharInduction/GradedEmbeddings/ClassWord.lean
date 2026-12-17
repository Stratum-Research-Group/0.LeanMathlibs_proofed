import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.WordPointClassMaps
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassMap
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible WordBaseData paramsOfConst representative_mem pointClass_representative
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k₀ : Type*} [Field k₀] {k K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsMoveSystemOfFamilies T S) (St : WordSetup S R sh) {ι : Type}

namespace WordSetup
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible WordBaseData paramsOfConst representative_mem pointClass_representative
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure.WordBaseData hiding classMap grade_classMap stepPoint stepPoint_eq_transformedPoint hasSameLeadingTerms_stepPoint wordPoint wordPoint_cons wordPoint_mem hasSameLeadingTerms_wordPoint aeval_residueAction aeval_reducedDenominator_of_grade_eq composeClassMaps composeClassMaps_cons composeClassMaps_eq_pointClass_wordPoint composeClassMaps_smul grade_composeClassMaps grade_pointClass_wordPoint grade_pointClass_eq_of_hasSameLeadingTerms pointClass_congr

noncomputable def classWord (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (y : PointClass k κ v) : PointClass k κ v :=
  Λ.foldr (fun l z => St.classMap hc (x ∘ l.1) (aeval x l.2) z) y

theorem classWord_cons (l : LetterParams ι (M * N)) (Λ : List (LetterParams ι (M * N))) (x : ι → κ)
    (y : PointClass k κ v) : St.classWord hc (l :: Λ) x y = St.classMap hc (x ∘ l.1) (aeval x l.2) (St.classWord hc Λ x y) :=
  rfl

theorem aeval_reducedDenominator_of_grade_eq {y z : PointClass k κ v} (h : S.xi z = S.xi y) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc z) = aeval α (St.reducedDenominator hc y) := by
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc z (representative_mem_pointsOver z) (by rw [toPointClass_representative]) α 0,
    St.aeval_reducedDenominator_eq_coeff_zero hc y (representative_mem_pointsOver z) (by rw [toPointClass_representative, h]) α 0]

include hc in
theorem grade_eq_of_hasSameLeadingTerms {P Q : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ v) (hQ : Q ∈ pointsOver k κ v) (h : HasSameLeadingTerms P Q) :
    S.xi (toPointClass Q hQ) = S.xi (toPointClass P hP) := by
  rw [hc.1, hc.1]; exact Quotient.sound h.symm

theorem grade_classMap (α : Fin (M * N) → κ) (s : κ) (z : PointClass k κ v) : S.xi (St.classMap hc α s z) = S.xi z := by
  by_cases h : aeval α (St.reducedDenominator hc z) = 0
  · rw [St.classMap_of_reducedDenominator_eq_zero hc h]
  · rw [St.classMap_of_reducedDenominator_ne_zero hc h]
    refine (grade_eq_of_hasSameLeadingTerms hc (representative_mem_pointsOver z) _ (St.B.hasSameLeadingTerms_transportedPoint _)).trans ?_
    rw [toPointClass_representative]

theorem grade_classWord (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (y : PointClass k κ v) :
    S.xi (St.classWord hc Λ x y) = S.xi y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih => rw [classWord_cons, grade_classMap, ih]

theorem aeval_residueAction (g : isometries k (OfResidueField κ)) (x : ι → κ) (q : MvPolynomial ι ℤ) :
    aeval (fun i => S.res g (x i)) q = S.res g (aeval x q) :=
  (MvPolynomial.comp_aeval_apply (f := x) ((S.res g : κ →+* κ).toIntAlgHom) q).symm

theorem classWord_smul (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (y : PointClass k κ v)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (g : isometries k (OfResidueField κ)) :
    St.classWord hc Λ (fun i => S.res g (x i)) (g • y) = g • St.classWord hc Λ x y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih =>
    rw [classWord_cons, classWord_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'), aeval_residueAction]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (St.classWord hc Λ x y)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_of_grade_eq hc (St.grade_classWord hc Λ x y)]; exact hu l List.mem_cons_self
    exact St.classMap_smul hc g _ (x ∘ l.1) _ hu'

open Classical in
noncomputable def pointStep (Q : K →ₐ[k] OfResidueField κ) (c : Fin (M * N + 1) → OfResidueField κ) : K →ₐ[k] OfResidueField κ :=
  if h : IsAdmissible v St.denominator Q c then St.B.transportedPoint h else Q

theorem pointStep_of_isAdmissible {Q : K →ₐ[k] OfResidueField κ} {c : Fin (M * N + 1) → OfResidueField κ} (h : IsAdmissible v St.denominator Q c) :
    St.pointStep Q c = St.B.transportedPoint h := dif_pos h

theorem hasSameLeadingTerms_pointStep (Q : K →ₐ[k] OfResidueField κ) (c : Fin (M * N + 1) → OfResidueField κ) : HasSameLeadingTerms Q (St.pointStep Q c) := by
  by_cases h : IsAdmissible v St.denominator Q c
  · rw [St.pointStep_of_isAdmissible h]; exact St.B.hasSameLeadingTerms_transportedPoint h
  · rw [pointStep, dif_neg h]; exact HasSameLeadingTerms.refl Q

noncomputable def pointWord (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] OfResidueField κ) :
    K →ₐ[k] OfResidueField κ :=
  Λ.foldr (fun l Q' => St.pointStep Q' (constParams (x ∘ l.1) (aeval x l.2))) Q

theorem pointWord_cons (l : LetterParams ι (M * N)) (Λ : List (LetterParams ι (M * N))) (x : ι → κ)
    (Q : K →ₐ[k] OfResidueField κ) :
    St.pointWord (l :: Λ) x Q = St.pointStep (St.pointWord Λ x Q) (constParams (x ∘ l.1) (aeval x l.2)) := rfl

theorem hasSameLeadingTerms_pointWord (Λ : List (LetterParams ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] OfResidueField κ) :
    HasSameLeadingTerms Q (St.pointWord Λ x Q) := by
  induction Λ with
  | nil => exact HasSameLeadingTerms.refl Q
  | cons l Λ ih => exact ih.trans (St.hasSameLeadingTerms_pointStep _ _)

theorem pointWord_mem_pointsOver (Λ : List (LetterParams ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] OfResidueField κ}
    (hQ : Q ∈ pointsOver k κ v) : St.pointWord Λ x Q ∈ pointsOver k κ v := fun f =>
  ((St.hasSameLeadingTerms_pointWord Λ x Q).norm_eq f).trans (hQ f)

include hc in
theorem grade_toPointClass_pointWord (Λ : List (LetterParams ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] OfResidueField κ}
    (hQ : Q ∈ pointsOver k κ v) : S.xi (toPointClass _ (St.pointWord_mem_pointsOver Λ x hQ)) = S.xi (toPointClass Q hQ) := by
  rw [hc.1, hc.1]
  exact Quotient.sound (St.hasSameLeadingTerms_pointWord Λ x Q).symm

theorem classWord_eq_toPointClass_pointWord (Λ : List (LetterParams ι (M * N))) (x : ι → κ) {y : PointClass k κ v}
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v)
    (hy : toPointClass Q hQ = y) : St.classWord hc Λ x y = toPointClass _ (St.pointWord_mem_pointsOver Λ x hQ) := by
  induction Λ with
  | nil => exact hy.symm
  | cons l Λ ih =>
    rw [classWord_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl')]
    have hxi : S.xi (toPointClass _ (St.pointWord_mem_pointsOver Λ x hQ)) = S.xi y := by rw [St.grade_toPointClass_pointWord hc Λ x hQ, hy]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (toPointClass _ (St.pointWord_mem_pointsOver Λ x hQ))) ≠ 0 := by
      rw [St.aeval_reducedDenominator_of_grade_eq hc hxi]; exact hu l List.mem_cons_self
    have ha := St.isAdmissible_constParams hc (St.pointWord_mem_pointsOver Λ x hQ) (rfl : S.xi (toPointClass _ _) = _) (aeval x l.2) hu'
    rw [St.classMap_eq_toPointClass_of_near hc hu' (St.pointWord_mem_pointsOver Λ x hQ) rfl ha le_rfl zero_lt_one (fun i => by simp)]
    exact toPointClass_congr (St.pointStep_of_isAdmissible ha).symm _ _

end WordSetup
end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
