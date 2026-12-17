import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedEmbeddingResidueField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation sameGradedSetoid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

variable {k₀ k K κ : Type*} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ]
  [Algebra k (OfResidueField κ)] [Algebra k K] (hT : CompatibleResidueGround k₀ k κ) {v : AbsoluteValue K ℝ}

include hT

noncomputable def residueFieldOfClass : GradedEmbedding k κ v → IntermediateField k₀ κ :=
  Quotient.lift (fun Q : pointsOver k κ v => hT.residueFieldOfPoint Q.1) fun _ _ h => hT.residueFieldOfPoint_eq_of_hasSameLeadingTerms h

theorem residueAut_mem_residueFieldOfClass_smul (g : isometries k (OfResidueField κ)) (x : GradedEmbedding k κ v) (c : κ) :
    c ∈ hT.residueFieldOfClass x → hT.residueAut g c ∈ hT.residueFieldOfClass (g • x) :=
  Quotient.inductionOn x fun Q => by
    rintro ⟨f, hf, rfl⟩
    exact ⟨f, (isometries.norm_apply g _).trans_le hf, hT.residueAut_coeff_zero g hf⟩

theorem residueAut_apply_eq_of_smul_eq (g : isometries k (OfResidueField κ)) (x : GradedEmbedding k κ v) :
    g • x = x → ∀ c ∈ hT.residueFieldOfClass x, hT.residueAut g c = c :=
  Quotient.inductionOn x fun Q h => by
    rintro _ ⟨f, hf, rfl⟩
    exact (hT.residueAut_coeff_zero g hf).trans (coeff_zero_eq_of_hasSameLeadingTerms (Quotient.exact h.symm) hf)

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
