import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FamilyPointEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianPresentation
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple

variable {k K E : Type*} [Field k] [Field K] [Algebra k K] [NormedField E] [IsUltrametricDist E]
  [Algebra k E] {v : AbsoluteValue K ℝ} {N : ℕ}

theorem norm_automorphism_or_symm_apply (T : GaussPointFamily k E v N) (b : Bool) (y : E) :
    ‖(if b then T.Φ else T.Φ.symm) y‖ = ‖y‖ := by
  cases b
  · have := T.norm_Φ (T.Φ.symm y)
    simp only [AlgEquiv.apply_symm_apply] at this
    simpa using this.symm
  · simpa using T.norm_Φ y

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
