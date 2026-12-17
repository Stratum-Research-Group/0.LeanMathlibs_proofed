import Desingularization.SemistableReduction.EquivariantFamilies.UniformNearnessOfPushedEmbedding
import Desingularization.SemistableReduction.StableCharts.StandingHypotheses
import Desingularization.SemistableReduction.StableCharts.TorusInvariantMonomialization
import Desingularization.SemistableReduction.StableCharts.BallLemmaAcrossValuations
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

theorem closeImpliesUniformlyNearStanding : Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness.CloseImpliesUniformlyNearStanding.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk K₀ j T N n nA a FF ℓA X Y H hJ hE₁ hF₁
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk).2
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 :=
    fun c hc => H.vff.2.1 c hc
  have hvt : ImmediateExtensions.IsTrivialOnBase k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) := hw
  have hE0 : HasLocalMonomialization (normValuation _) K₀ := by
    have h0 := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at h0
  have hEK : HasLocalMonomialization (normValuation _) (adjoinTuple K₀ T) :=
    (torusInvariantGaussAndLocalMonomialization_of_perfectBaseField hw K₀ j T N a H.ess H.ai H.ga
      (fun i => (H.tor i).elim fun t ht => ⟨FF t, ht⟩)).2 hE0
  exact PointOnRange.closeImpliesUniformlyNear_of_pushedEmbeddingSpec hw (Desingularization.SemistableReduction.Charts.TrivialOnBase.expNegEpsMonotoneTendstoOne_of_isTrivialOnBase hvt) (Desingularization.SemistableReduction.Charts.TrivialOnBase.existsLiftOfNearPoint_of_isTrivialOnBase hvt) hEK
    (hJ k κ p hrk (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA)
    (Desingularization.SemistableReduction.FormalFlows.BallLemma.ballLemmaAcrossValuations k κ p hrk (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA)
    Y H.preserves_center_lowers_corank hE₁ hF₁

end Desingularization.SemistableReduction.EquivariantActions
