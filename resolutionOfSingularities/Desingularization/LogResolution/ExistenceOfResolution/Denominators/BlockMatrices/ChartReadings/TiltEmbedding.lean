import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart.LinkedChart
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChartGeometry.LinkedChartGeometry
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TiltChart.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TiltWithProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.Algebra.DualNumber
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.BlockMatrices.ChartReadings.TiltEmbedding
universe u

section

open NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
  {red : Λ →+* kb} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV l}
  {TD : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltWithProductCharts Vp Λ kb red KV l FV} {ek : kb →+* ZMod p} {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K₀ 0} {N : ℕ}
  {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l KV} {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV}

section
variable {KY : Type u} [Field KY] [Algebra kb KY] (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.BlockMatrices.ChartReadings.tiltEmbeddingToChartAlgebra (a : Fin G.numCharts) : (G.linkedChart a).doubleChart.doubleChart.Rb →+* G.chartAlgebra a :=
  (G.tiltEmbedding.toRingHom.comp (G.linkedChart a).doubleChart.doubleChart.Rb.val.toRingHom).codRestrict (G.chartAlgebra a) (fun x => G.tiltEmbedding_mem_chartAlgebra a x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.BlockMatrices.ChartReadings.coe_tiltEmbeddingToChartAlgebra (a : Fin G.numCharts) (x : (G.linkedChart a).doubleChart.doubleChart.Rb) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.BlockMatrices.ChartReadings.tiltEmbeddingToChartAlgebra G a x : G.chartAlgebra a) : KY) = G.tiltEmbedding (x : TD.Kb) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.BlockMatrices.ChartReadings.TiltEmbedding
