import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightComponents
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem weightGradingExists : WeightGradingExists k := by
  intro A B i μ N hc
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  refine ⟨PowerWeightGradings.powGrading i μ hμ hc.gen, PowerWeightGradings.powGrading_component i μ hμ hc.gen, ?_⟩
  intro L x hx
  exact PowerWeightGradings.exists_hasWeight_of_mem_component A B i μ N hc L x hx
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
