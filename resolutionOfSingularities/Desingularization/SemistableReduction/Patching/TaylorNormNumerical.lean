import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.Patching.MaxDerivNormMulIdeal
namespace Desingularization.SemistableReduction.Cubes

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem taylorNormNumericalProperties_of_taylorMap (L : LocalAlgebraInputs k) (FC : FamilyResults k) (T : TaylorMapComputesDerivNormAndBallSup k) : TaylorNormNumericalProperties k := by
  intro K _ _ j F s J hs hJ w hw
  refine ⟨TaylorNormNumericalProperties.modelBoundsTaylorNorm_iff L T hs hJ hw, fun hg => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := TaylorNormNumericalProperties.maxDerivNorm_ballSup_of_isGoodAtCenter L T hs hJ hw hg
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9,
    fun g hπ hgq hpr => TaylorNormNumericalProperties.maxDerivNorm_ballSup_mulIdeal L FC T hs hJ hw hg hπ hgq hpr⟩

end Desingularization.SemistableReduction.Cubes
