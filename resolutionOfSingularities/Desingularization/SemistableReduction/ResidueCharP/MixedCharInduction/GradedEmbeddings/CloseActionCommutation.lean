import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ThetaAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ComposableMoves
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointsOver
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordActionFold
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_add RealHahnSeriesField.norm_C_le_one IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding pointClass_foldr_letter_act exists_pointClass_theta_act isIsometricPoint_of_mem_pointsOverValuation isLegal_of_isMove move_pointClass_of_isMove isClose_iff_isNear isClose_act_act_add isClose_act_isMove_of_commute isClose_act_isMove_of_move_eq isNear_of_pointClass_eq norm_add_le_one exists_not_isClose_act normAbsoluteValue pointClass_eq_of_isNear
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding mem_pointsOverValuation_of_isMove
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [Algebra k₀ κ]
  [hT : CompatibleResidueGround k₀ k κ] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

section
variable [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : PointClass k κ (normAbsoluteValue K), MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : PointClass k κ (normAbsoluteValue K), (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (hExt : IsEquivariantExtension S R sh u h)
  {e : ℕ} (α : Fin e → Fin (M * N) → k₀)
  (hα : ∀ y₀ j, MvPolynomial.aeval (fun i => algebraMap k₀ κ (α j i)) (u y₀) ≠ 0)
  (Θb : (Fin e → κ) → PointClass k κ (normAbsoluteValue K) → PointClass k κ (normAbsoluteValue K))
  (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 =
    ((wordEval (h y₀) (fun _ => 1) (fun j i => algebraMap k₀ κ (α j i)) s).1 y).1)
  (ℓ : Fin e → EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) 1)
  (hstep : ∀ j P hP (s : OfResidueField κ), ‖s‖ ≤ 1 → ∃ hQ,
    ((h (toPointClass P hP) (fun i => algebraMap k₀ κ (α j i)) (s.coeff 0)).1 ⟨toPointClass P hP, rfl⟩).1 =
      toPointClass ((ℓ j).act P ![s]) hQ)
  (Θ : EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) e)
  (hfold : ∀ P s, IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
    Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P)
include hExt hα hΘ hstep hfold

theorem exists_toPointClass_act_eq {P : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) (s : Fin e → OfResidueField κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) : ∃ hQ, toPointClass (Θ.act P s) hQ = Θb (fun i => (s i).coeff 0) (toPointClass P hP) := by
  rw [hfold P s (isIsometricPoint_of_mem_pointsOver hP) hs]
  exact ⟨_, toPointClass_foldr_act hExt α hα Θb hΘ ℓ hstep hP s hs⟩

theorem isClose_act_act_add (hadd : ∀ s t y, Θb (s + t) y = Θb s (Θb t y)) {P : K →ₐ[k] OfResidueField κ}
    (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) (s c : Fin e → OfResidueField κ) (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    IsClose (Θ.act (Θ.act P s) c) (Θ.act P (s + c)) := by
  obtain ⟨h1, e1⟩ := exists_toPointClass_act_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hP s hs
  obtain ⟨h2, e2⟩ := exists_toPointClass_act_eq hExt α hα Θb hΘ ℓ hstep Θ hfold h1 c hc
  have hsc : ∀ i, ‖(s + c) i‖ ≤ 1 := fun i => norm_add_le_one (hs i) (hc i)
  obtain ⟨h3, e3⟩ := exists_toPointClass_act_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hP (s + c) hsc
  refine isClose_iff_isNear.2 (isNear_of_toPointClass_eq (hP := h2) (hQ := h3) ?_)
  rw [e2, e1, e3, ← hadd]
  congr 1
  funext i
  simp only [Pi.add_apply]
  rw [TeichmullerSeries.coeff_zero_add_of_norm_le_one (hs i) (hc i)]
  ring

theorem exists_not_isClose_act (hne : ∀ y, ∃ s, Θb s y ≠ y) {P : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ (normAbsoluteValue K)) :
    ∃ s : Fin e → OfResidueField κ, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsClose P (Θ.act P s) := by
  obtain ⟨sb, hsb⟩ := hne (toPointClass P hP)
  refine ⟨fun i => TeichmullerSeries.teichmullerHom (sb i), fun i => TeichmullerSeries.norm_teichmullerHom_le_one _, fun hn => hsb ?_⟩
  obtain ⟨h1, e1⟩ := exists_toPointClass_act_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hP _ fun i => TeichmullerSeries.norm_teichmullerHom_le_one (sb i)
  have e2 : (fun i => (TeichmullerSeries.teichmullerHom (sb i)).coeff 0) = sb := funext fun i => TeichmullerSeries.coeff_teichmullerHom_zero _
  rw [e2] at e1
  rw [← e1]
  exact (toPointClass_eq_of_isNear hP h1 (isClose_iff_isNear.1 hn)).symm

theorem isClose_act_move_comm_of_isGradedTrivialFamily (hC : IsMoveSystemOfFamilies T S) (t : I) (hgt : S.IsGradedTrivialFamily t)
    (hcomm : ∀ i b s y, S.IsGradedTrivialFamily i → S.IsLegal y b →
      Θb s (S.mv (i, true) b y) = S.mv (i, true) b (Θb s y))
    {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K)) {a' : Fin N → OfResidueField κ} {s : Fin e → OfResidueField κ}
    (hs : ∀ i, ‖s i‖ ≤ 1) {Q₁ Q₂ : K →ₐ[k] OfResidueField κ} (h1 : (T t).IsMove true a' Q Q₁)
    (h2 : (T t).IsMove true a' (Θ.act Q s) Q₂) : IsClose (Θ.act Q₁ s) Q₂ := by
  have hQ₁ := mem_pointsOver_of_isMove h1
  obtain ⟨hΘQ, eΘQ⟩ := exists_toPointClass_act_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hQ s hs
  obtain ⟨hΘQ₁, eΘQ₁⟩ := exists_toPointClass_act_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hQ₁ s hs
  have m1 := move_toPointClass_of_isMove hC hQ h1
  have m2 := move_toPointClass_of_isMove hC hΘQ h2
  refine isClose_iff_isNear.2 (isNear_of_toPointClass_eq (hP := hΘQ₁) (hQ := mem_pointsOver_of_isMove h2) ?_)
  rw [eΘQ₁, ← m1, hcomm t _ _ _ hgt (isLegal_of_isMove hC hQ h1), ← eΘQ, m2]

theorem isClose_act_move_comm_of_class_eq (hC : IsMoveSystemOfFamilies T S) (t : I) {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ (normAbsoluteValue K))
    {a' : Fin N → OfResidueField κ} {s s' : Fin e → OfResidueField κ} (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i‖ ≤ 1)
    (hcm : Θb (fun i => (s i).coeff 0) (S.mv (t, true) (fun j => (a' j).coeff 0) (toPointClass Q hQ)) =
      S.mv (t, true) (fun j => (a' j).coeff 0) (Θb (fun i => (s' i).coeff 0) (toPointClass Q hQ)))
    {Q₁ Q₂ : K →ₐ[k] OfResidueField κ} (h1 : (T t).IsMove true a' Q Q₁)
    (h2 : (T t).IsMove true a' (Θ.act Q s') Q₂) : IsClose (Θ.act Q₁ s) Q₂ := by
  have hQ₁ := mem_pointsOver_of_isMove h1
  obtain ⟨hΘQ, eΘQ⟩ := exists_toPointClass_act_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hQ s' hs'
  obtain ⟨hΘQ₁, eΘQ₁⟩ := exists_toPointClass_act_eq hExt α hα Θb hΘ ℓ hstep Θ hfold hQ₁ s hs
  have m1 := move_toPointClass_of_isMove hC hQ h1
  have m2 := move_toPointClass_of_isMove hC hΘQ h2
  refine isClose_iff_isNear.2 (isNear_of_toPointClass_eq (hP := hΘQ₁) (hQ := mem_pointsOver_of_isMove h2) ?_)
  rw [eΘQ₁, ← m1, hcm, ← eΘQ, m2]

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
