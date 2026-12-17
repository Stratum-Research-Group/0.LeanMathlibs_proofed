import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.InducedActionTransport
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames

theorem actsOnGoodPoints_of_taylorMapUniquenessDisplacement {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) : ActsOnGoodPoints k p := by
  intro K P _ _ _ _ _ _ v η j U _ h H σ hiso hact
  have : CompleteSpace P := GaussPointCardinality.completeSpace_of_sphericallyComplete U.big.sph
  refine ⟨ContractiveEvaluation.norm_sub_sum_constantCoeff_lt_one_of_isInducedAction U hUU h H σ hiso hact, ?_⟩
  intro x hx
  exact ContractiveEvaluation.exists_isBoundedCloseToInclusion_transport U hUU h H σ hiso hact x hx

end Desingularization.SemistableReduction.AnalyticFrames
