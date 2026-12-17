import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.BaseMaps
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.Compatibility
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts.IntegralClosure
import Desingularization.FunctorialResolution.FormalTubes.NonZeroDivisors
import Desingularization.FunctorialResolution.FormalTubes.NormalCharts.FiniteTypeNormal
import Desingularization.FunctorialResolution.FormalTubes.TubeTheorem
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.ReducedCompletions
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.TailGeneration
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartProperties
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowups
set_option synthInstance.maxHeartbeats 400000

universe u

section

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalCrossings_of_tubeChartBlowups : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsOfTubeChartBlowups.{u} := by
  intro k _ _ A K _ _ _ _ Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d hP hSn i j a' b' hi hj h₁ h₂
  dsimp only
  intro g Jm hg JS hJS hfun
  letI : Algebra k ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) :=
    ((algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)).comp
      (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
  have hact := hP.1
  have hch := hP.2.1
  have hcf := hP.2.2.1
  have hcov := hP.2.2.2.1
  have hco := hP.2.2.2.2.1
  have hER := hP.2.2.2.2.2.1
  have h12 := hP.2.2.2.2.2.2.2.2.1
  have hcoh := hP.2.2.2.2.2.2.2.2.2.2 hco
  letI : Algebra k ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) :=
    ((algebraMap (S.TubeRing i j) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)).comp
      (algebraMap k (S.TubeRing i j))).toAlgebra
  refine (h12 i j a' b' hi hj h₁ h₂ g Jm hg).elim fun JB hJB => ?_
  refine (_root_.Desingularization.FunctorialResolution.FormalTubes.tube_step_three_of_consts k (Q.Chart h₁ h₂) (T6.chart i j a' b' hi hj h₁ h₂).fiberData S.h₃
    (T6.chart i j a' b' hi hj h₁ h₂).bound_constant (S.TubeRing i j) (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.innerBound S.M S.tubeLevel
    (by rw [(T6.chart i j a' b' hi hj h₁ h₂).fiberData_height]; exact S.consts) g Jm hg).elim fun θ hθ => ?_
  have e : algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)
      ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter) =
      algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)
      (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter :=
    congrArg _ (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction_parameter
  have hNC := _root_.Desingularization.FunctorialResolution.FormalTubes.charts_isNoetherianRing k (Q.Chart h₁ h₂) (T6.chart i j a' b' hi hj h₁ h₂).fiberData (S.TubeRing i j)
    (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.tubeLevel S.innerBound S.M g Jm
  have hFN := _root_.Desingularization.FunctorialResolution.FormalTubes.chartsFiniteTypeAndNormal k (Q.Chart h₁ h₂) (T6.chart i j a' b' hi hj h₁ h₂).fiberData (S.TubeRing i j)
    (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.tubeLevel S.innerBound S.M ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianDet g Jm)
  have hRA : IsReduced ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) := by
    haveI := (T6.chart i j a' b' hi hj h₁ h₂).fiberData.reduced
    exact isReduced_of_injective ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm).val Subtype.val_injective
  have hTA : algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)
      ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter) ∈
      nonZeroDivisors ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) := by
    rw [e]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.algebraMap_T_mem_nonZeroDivisors_targetChart (T6.chart i j a' b' hi hj h₁ h₂).embeddingData g Jm
  have hJS' : algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)
      ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter) ^ (k₀ * d) ∈ JS := by
    rw [e]; exact hJS
  let θk := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.algHomOfIsTheta (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.tubeLevel S.innerBound S.M g Jm θ hθ.1
  have H := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.completionChart_normalCrossings_reduced k
    ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)
    ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)
    (algebraMap (S.TubeRing i j) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)
      (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter)
    (algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)
      ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter))
    (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim θk hNC.2 hRA hFN.2.2.2 hFN.2.2.1 hTA hNC.1
    (_root_.Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.algebraMap_T_mem_nonZeroDivisors_sourceChart (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.tubeLevel S.innerBound S.M g Jm) hθ.1.2.1
    hθ.2 S.FrameVariables (S.frameDeterminant k) (k₀ * d) (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.exists_eval_determinantPolynomial_ne_zero S) _ (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.map_determinantPolynomial S _)
  rw [← e]
  exact H JB JS hJB.1 hJS' hJB.2.1 (hSn i j a' b' hi hj h₁ h₂ g Jm hg JB hJB.1 hJB.2.1 hJB.2.2)
    (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.completionChart_tail_generation
      (algebraMap (S.TubeRing i j) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) _ _ e
      (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim θk
      (S.frameDeterminant k) _ (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.map_determinantPolynomial S _) JB JS fun κ _ _ hκ ηC η₁ ξ hC hξ h0 h1 =>
      _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.tube_chart_compatible S (T6.chart i j a' b' hi hj h₁ h₂) g Jm hρ F Ach ci cj hh J d hact hch hcf hcov hco hER hcoh
        θ hθ.1 hκ ηC η₁ ξ JB JS hC hξ h0 h1 (hJB.2.2 κ hκ) (hfun κ hκ))

end

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowups
