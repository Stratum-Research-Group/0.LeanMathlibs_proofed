import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberGroupWithGaloisAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveComposition
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

variable {k₀ k K κ : Type*} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k₀ κ] [Algebra k₀ k]
  [Algebra k (RealHahnSeriesField κ)] [Algebra k K] (hT : CoeffsInBaseField k₀ k κ) {v : AbsoluteValue K ℝ}
include hT

noncomputable def gradedEmbeddingResidueField : GradedEmbedding k κ v → IntermediateField k₀ κ :=
  Quotient.lift (fun Q : pointsOverValuation k κ v => hT.residueIntermediateField Q.1) fun _ _ h => hT.residueIntermediateField_eq_of_hasSameLeadingTerms h

theorem gradedEmbeddingResidueField_mk (Q : pointsOverValuation k κ v) : hT.gradedEmbeddingResidueField (Quotient.mk (sameGradedSetoid k κ v) Q) = hT.residueIntermediateField Q.1 := rfl

theorem residueAutHom_mem_gradedEmbeddingResidueField_smul (g : isometries k (RealHahnSeriesField κ)) (x : GradedEmbedding k κ v) (c : κ) : c ∈ hT.gradedEmbeddingResidueField x → hT.residueAutHom g c ∈ hT.gradedEmbeddingResidueField (g • x) :=
  Quotient.inductionOn x fun Q => by
    rintro ⟨f, hf, rfl⟩
    exact ⟨f, (isometries.norm_apply g _).trans_le hf, hT.residueAutHom_coeff_zero g hf⟩

theorem residueAutHom_eq_self_of_smul_eq (g : isometries k (RealHahnSeriesField κ)) (x : GradedEmbedding k κ v) : g • x = x → ∀ c ∈ hT.gradedEmbeddingResidueField x, hT.residueAutHom g c = c :=
  Quotient.inductionOn x fun Q h => by
    rintro _ ⟨f, hf, rfl⟩
    exact (hT.residueAutHom_coeff_zero g hf).trans (coeff_zero_eq_of_hasSameLeadingTerms (Quotient.exact h.symm) hf)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
