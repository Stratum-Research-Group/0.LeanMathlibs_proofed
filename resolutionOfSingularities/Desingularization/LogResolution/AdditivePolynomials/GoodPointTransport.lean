import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.InducedActionGoodPoint
universe u
namespace Desingularization.LogResolution.AnalyticFrames

theorem actionTransportsGoodPoints_of_ringHomUniqueAndDisplaced {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p) : ActionTransportsGoodPoints k p := by
  intro K P _ _ _ _ _ _ v η j U _ h H σ hiso hact
  have : CompleteSpace P := GaussPointExtension.completeSpace_of_sphericallyComplete U.big.sph
  refine ⟨ContractiveFiniteSums.norm_map_sub_sum_lt_one_of_isInducedAction U hUU h H σ hiso hact, ?_⟩
  intro x hx
  exact ContractiveFiniteSums.exists_isGoodPoint_compatible_of_isInducedAction U hUU h H σ hiso hact x hx

end Desingularization.LogResolution.AnalyticFrames
