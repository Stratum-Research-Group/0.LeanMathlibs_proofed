import Desingularization.SemistableReduction.SeriesFamilies.MuPowerGrading
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.HomogeneousElementsOfPieces
namespace Desingularization.SemistableReduction.BallFamilies

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsMuPowerGrading : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsMuPowerGrading k := by
  intro A B i μ N hc
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  refine ⟨WeightGrading.powGrading i μ hμ hc.gen, WeightGrading.coe_powGrading_piece_eq_setOf_hasMuWeight i μ hμ hc.gen, ?_⟩
  intro L x hx
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WeightGrading.exists_hasMuWeight_of_mem_piece A B i μ N hc L x hx

end Desingularization.SemistableReduction.BallFamilies
