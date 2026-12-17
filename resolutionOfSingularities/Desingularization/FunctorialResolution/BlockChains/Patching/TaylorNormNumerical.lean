import Desingularization.SemistableReduction.Patching.TaylorNormNumerical
import Desingularization.FunctorialResolution.BlockChains.Patching.MaxDerivNormMulIdeal
namespace Desingularization.SemistableReduction.Cubes

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.taylorNormNumericalProperties_of_taylorMap (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (T : TaylorMapComputesDerivNormAndBallSup k) : TaylorNormNumericalProperties k := by
  intro K _ _ j F s J hs hJ w hw
  refine ⟨_root_.Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties.modelBoundsTaylorNorm_iff_of_blockChain L T hs hJ hw, fun hg => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := _root_.Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties.maxDerivNorm_ballSup_of_isGoodAtCenter_of_blockChain L T hs hJ hw hg
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9,
    fun g hπ hgq hpr => _root_.Desingularization.SemistableReduction.Cubes.TaylorNormNumericalProperties.maxDerivNorm_ballSup_mulIdeal_of_blockChain L FC T hs hJ hw hg hπ hgq hpr⟩

end Desingularization.SemistableReduction.Cubes
