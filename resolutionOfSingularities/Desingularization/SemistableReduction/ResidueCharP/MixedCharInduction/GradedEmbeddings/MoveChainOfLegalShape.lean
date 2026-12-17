import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveChainOfLegalShape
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding MoveChain IsPointWithResidueIn exists_moveChain_of_isLegalShape
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding residueFieldAdjoin evalShape_cons isLegalShape_of_cons move_false_eq_shift applyShapeLetter_inl applyShapeLetter_inr
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {I : Type*} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

theorem exists_moveChain_of_isLegalShape (hc : IsMoveSystemOfFamilies T S) {P₀ : K →ₐ[k] OfResidueField κ} (α₀ : Fin (M * N) → κ) (dv : Fin N → κ)
    (hdv : ∀ y : PointClass k κ v, S.L (S.xi y) ≤ residueBound P₀ α₀ → S.IsLegal y dv) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q : K →ₐ[k] OfResidueField κ) (hQ : Q ∈ pointsOver k κ v),
    S.IsLegalShape R l (fun i j => α₀ (finProdFinEquiv (i, j))) (dv j₀) (toPointClass Q hQ) →
    S.L (S.xi (toPointClass Q hQ)) ≤ residueBound P₀ α₀ →
    ∃ (Q' : K →ₐ[k] OfResidueField κ) (hQ' : Q' ∈ pointsOver k κ v),
      toPointClass Q' hQ' = S.evalShape R l (fun i j => α₀ (finProdFinEquiv (i, j))) (dv j₀) (toPointClass Q hQ) ∧
      S.L (S.xi (toPointClass Q' hQ')) ≤ residueBound P₀ α₀ ∧ MoveChain T i₀ α₀ dv (IsOverWithBoundedResidues (v := v) P₀ α₀) l Q Q'
  | [], Q, hQ, _, hL => ⟨Q, hQ, rfl, hL, rfl⟩
  | x :: l, Q, hQ, hleg, hL => by
    have hok : ∀ Q' (hQ' : Q' ∈ pointsOver k κ v), S.L (S.xi (toPointClass Q' hQ')) ≤ residueBound P₀ α₀ →
        IsOverWithBoundedResidues (v := v) P₀ α₀ Q' := fun Q' hQ' h => ⟨hQ', fun c hc' => by
      rw [← hc.2.1 Q' hQ'] at hc'; exact h hc'⟩
    have hleg' := isLegalShape_of_isLegalShape_cons R hleg
    rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalShape_cons]
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · have hl0 : S.IsLegal (toPointClass Q hQ) fun m => α₀ (finProdFinEquiv (j, m)) := by
        have := hleg [] l (i, b) j rfl
        exact this
      have hl1 : S.IsLegal (toPointClass Q hQ) fun m => (TeichmullerSeries.teichmullerHom (α₀ (finProdFinEquiv (j, m)))).coeff 0 := by
        simpa only [TeichmullerSeries.coeff_teichmullerHom_zero] using hl0
      obtain ⟨Q', hQ', hmv, hcl⟩ := hc.2.2.2.2 i b Q hQ (fun m => TeichmullerSeries.teichmullerHom (α₀ (finProdFinEquiv (j, m))))
        (fun m => TeichmullerSeries.norm_teichmullerHom_le_one _) hl1
      simp only [TeichmullerSeries.coeff_teichmullerHom_zero] at hcl
      have hL' : S.L (S.xi (toPointClass Q' hQ')) ≤ residueBound P₀ α₀ := by
        rw [← hcl]
        refine (S.L_mv (i, b) _ (toPointClass Q hQ) hl0).trans (sup_le hL ?_)
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨m, rfl⟩
        exact le_sup_right (a := hT.residueFieldOfPoint P₀) (IntermediateField.subset_adjoin k₀ _ ⟨_, rfl⟩)
      rw [letterStep_inl, hcl] at hleg'
      obtain ⟨Q'', hQ'', e, hL'', hch⟩ := exists_moveChain_of_isLegalShape hc α₀ dv hdv l Q' hQ' hleg' hL'
      exact ⟨Q'', hQ'', e.trans (by rw [letterStep_inl, hcl]), hL'', Q', hok Q' hQ' hL', hmv, hch⟩
    · have hl0 : S.IsLegal (toPointClass Q hQ) dv := hdv _ hL
      have hl1 : S.IsLegal (toPointClass Q hQ) fun m => (TeichmullerSeries.teichmullerHom (dv m)).coeff 0 := by
        simpa only [TeichmullerSeries.coeff_teichmullerHom_zero] using hl0
      obtain ⟨Q', hQ', hmv, hcl⟩ := hc.2.2.2.2 i₀ b Q hQ (fun m => TeichmullerSeries.teichmullerHom (dv m))
        (fun m => TeichmullerSeries.norm_teichmullerHom_le_one _) hl1
      simp only [TeichmullerSeries.coeff_teichmullerHom_zero] at hcl
      have hrho : S.mv (i₀, b) dv (toPointClass Q hQ) = R.rho (if b then dv j₀ else -dv j₀) (toPointClass Q hQ) := by
        cases b
        · exact move_false_eq_shift_neg R _ dv hl0
        · exact R.rho_mv _ dv hl0
      have hL' : S.L (S.xi (toPointClass Q' hQ')) ≤ residueBound P₀ α₀ := by
        rw [← hcl, hrho, R.rho_xi]; exact hL
      rw [letterStep_inr, ← hrho, hcl] at hleg'
      obtain ⟨Q'', hQ'', e, hL'', hch⟩ := exists_moveChain_of_isLegalShape hc α₀ dv hdv l Q' hQ' hleg' hL'
      exact ⟨Q'', hQ'', e.trans (by rw [letterStep_inr, ← hrho, hcl]), hL'', Q', hok Q' hQ' hL', hmv,
        hch⟩

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
