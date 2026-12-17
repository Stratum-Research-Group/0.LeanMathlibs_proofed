import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.MaxTaylorCoeffNormMul
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem logOrderNumericalProperties_of_taylorMapComputesNorms (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) (T : TaylorMapComputesNorms vk) : LogOrderNumericalProperties vk := by
  intro K _ _ j F s J hs hJ w hw
  refine ⟨LogOrderNumericalProperties.modelBoundsIdealAt_iff L T hs hJ hw, fun hg => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := LogOrderNumericalProperties.maxTaylorCoeffNorm_properties_of_hasLogCoordinatesAtCenter L T hs hJ hw hg
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9,
    fun g hπ hgq hpr => LogOrderNumericalProperties.maxTaylorCoeffNorm_supNormOnBall_idealMul_eq_mul L FC T hs hJ hw hg hπ hgq hpr⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
