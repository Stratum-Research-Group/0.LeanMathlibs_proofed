import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

theorem exists_ne_zero_mulVec_eq_zero_of_map {k E : Type*} [Field k] [Field E] [Algebra k E] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n k) (c : n → E) (hc : c ≠ 0)
    (hA : (A.map (algebraMap k E)).mulVec c = 0) : ∃ e : n → k, e ≠ 0 ∧ A.mulVec e = 0 := by
  by_contra hno
  push Not at hno
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro e he
    by_contra h
    exact hno e h he
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin hker
  set B := LinearMap.toMatrix' G
  have hBA : B * A = 1 := by
    have := congrArg LinearMap.toMatrix' hG
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at this
  have hBA' : B.map (algebraMap k E) * A.map (algebraMap k E) = 1 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]
  apply hc
  rw [← Matrix.one_mulVec c, ← hBA', ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero]

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
