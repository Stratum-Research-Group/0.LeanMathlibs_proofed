import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedClassResidueField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open Pointwise

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField GradedEmbedding PointClass pointsOverValuation sameGradedSetoid pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding smul_eq_of_mem_gradedTrivial coe_smul comp_mem_pointsOverValuation smul_pointClass gradedClass gradedClass_pointClass_eq_iff gradedClass_smul gradedClass_pointClass exists_eq_pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)] {n : ℕ}
variable {v : AbsoluteValue K ℝ}

theorem exists_eq_toPointClass (y : PointClass k κ v) : ∃ Q hQ, y = toPointClass Q hQ := by
  obtain ⟨Q, hQ, e⟩ := y.2
  exact ⟨Q, hQ, Subtype.ext e⟩

theorem comp_mem_pointsOver (g : isometries k (OfResidueField κ)) {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v) :
    ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q ∈ pointsOver k κ v :=
  fun f => (isometries.norm_apply g (Q f)).trans (hQ f)

theorem smul_toPointClass (g : isometries k (OfResidueField κ)) {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v) :
    g • toPointClass Q hQ = toPointClass _ (comp_mem_pointsOver g hQ) := rfl

theorem coe_smul (g : isometries k (OfResidueField κ)) (y : PointClass k κ v) : (g • y).1 = g • y.1 := rfl

noncomputable def gradedClass (y : PointClass k κ v) : GradedEmbedding k κ v :=
  Quotient.mk (sameGradedSetoid k κ v) ⟨y.2.choose, y.2.choose_spec.1⟩

theorem gradedClass_toPointClass (Q : K →ₐ[k] OfResidueField κ) (hQ : Q ∈ pointsOver k κ v) :
    gradedClass (toPointClass Q hQ) = Quotient.mk (sameGradedSetoid k κ v) ⟨Q, hQ⟩ :=
  Quotient.sound (toNearQuotient_eq_iff.1 (toPointClass Q hQ).2.choose_spec.2.symm).hasSameLeadingTerms

theorem gradedClass_eq_iff {P Q : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ v) (hQ : Q ∈ pointsOver k κ v) :
    gradedClass (toPointClass P hP) = gradedClass (toPointClass Q hQ) ↔ HasSameLeadingTerms P Q := by
  rw [gradedClass_toPointClass, gradedClass_toPointClass]
  exact Quotient.eq

theorem gradedClass_smul (g : isometries k (OfResidueField κ)) (y : PointClass k κ v) : gradedClass (g • y) = g • gradedClass y := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y
  rw [smul_toPointClass, gradedClass_toPointClass, gradedClass_toPointClass]
  rfl

theorem smul_eq_self_of_mem_gradedTrivial {g : isometries k (OfResidueField κ)} (hg : (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ)) (x : GradedEmbedding k κ v) :
    g • x = x :=
  Quotient.inductionOn x fun Q => Quotient.sound (hasSameLeadingTerms_comp_of_mem_gradedTrivial Q.1 hg).symm

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
