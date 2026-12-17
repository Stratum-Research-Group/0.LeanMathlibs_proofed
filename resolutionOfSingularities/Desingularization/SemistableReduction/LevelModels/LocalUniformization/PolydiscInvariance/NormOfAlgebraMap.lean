import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] {η : SeminormPoint vk K} {P : K →ₐ[k] Ω}

theorem IsIsometricEmbedding.norm_algebraMap (hP : IsIsometricEmbedding η P) (c : k) : ‖algebraMap k Ω c‖ = ((vk c : NNReal) : ℝ) := by
  rw [← P.commutes c, hP.2.1, hP.2.2]

theorem IsIsometricEmbedding.normValuation_algebraMap (hP : IsIsometricEmbedding η P) (c : k) : normValuation Ω (algebraMap k Ω c) = vk c :=
  NNReal.coe_injective (hP.norm_algebraMap c)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
