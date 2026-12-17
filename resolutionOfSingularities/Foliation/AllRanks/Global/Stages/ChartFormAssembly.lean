import Foliation.AllRanks.Global.Stages.ResolutionFromChartInputs
import Foliation.AllRanks.Global.Stages.RootChartEtaleLocal
import Foliation.AllRanks.Global.Stages.ChartIdealsGlueOfDescent
import Foliation.AllRanks.Global.Stages.ChartIdealDescent
import Foliation.AllRanks.Global.Stages.ChartCoverByKinds
import Foliation.AllRanks.Global.Stages.ChartIdealFamilies
import Foliation.AllRanks.Global.Stages.CoarseIdealStep
import Foliation.AllRanks.Global.Stages.PullbackIdealQuasiCoherence
import Foliation.AllRanks.Global.Stages.EtaleChartPrimesLieOver
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.AllRanks.Global.Stages.NextChartsLieOver
import Foliation.AllRanks.Global.Stages.NormalizationFiniteType
import Foliation.AllRanks.Global.Stages.CentreLiesOverNonEtaleLocus
import Foliation.AllRanks.Global.Stages.PresentationsExist
import Foliation.AllRanks.Global.Stages.FinalStageUnderLift
import Foliation.AllRanks.Global.Stages.DerivationLiftInitialSystem
import Foliation.AllRanks.Global.Stages.TangentChartCombinationInputs
import Foliation.AllRanks.Global.Stages.InitialSystemZigzag
import Foliation.AllRanks.Global.Stages.NormalizationInside
import Foliation.AllRanks.Global.Stages.PullbackIdealComparison
import Foliation.AllRanks.Global.Stages.TangentChartCombinationProved
import Foliation.AllRanks.Global.Stages.DerivationLiftInitialStage
import Foliation.AllRanks.Global.Stages.CoarseIdealFromData
import Foliation.AllRanks.Global.Stages.FinalChartsGoodFromFreeTangent
import Foliation.AllRanks.Global.Stages.FreeTangentFromStageAction
import Foliation.AllRanks.Global.Stages.AdmissibleOffZ
import Foliation.AllRanks.Global.Stages.EtaleChartTransferOfFibreProduct
import Foliation.AllRanks.Global.Stages.AdmissibleOnZ
import Foliation.AllRanks.Global.Stages.QuotientChartOfClosedPoints
import Foliation.AllRanks.Global.Stages.FibreJoinEtale
import Foliation.AllRanks.Global.Stages.EtaleDescent
import Foliation.AllRanks.Global.Stages.CoarseIdealExists
import Foliation.AllRanks.Global.Stages.FinalChartsGoodFromStageAction
import Foliation.AllRanks.Global.Stages.ChartsEtaleOverBaseOffCentre
import Foliation.AllRanks.Global.Stages.NextSystemOfZigzags
import Foliation.AllRanks.Global.Stages.LocallyFreeLastStage
import Foliation.AllRanks.Global.Stages.TwistOfPrimes
import Foliation.AllRanks.Global.Stages.QuotientChartAtClosedPoints
import Foliation.AllRanks.Global.Stages.GoodNearPrimes
import Foliation.AllRanks.Global.Stages.ZigzagStepInputsProved

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages Desingularization.LogRegularModels Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section OmuE

variable {K' : IntermediateField k E} {μ : AddValuation K' (WithTop ℤ)}

theorem zero_mem_valuationRingIn : (0 : E) ∈ InvariantIdeals.valuationRingIn K' μ := by
  refine ⟨K'.zero_mem, ?_⟩
  have : (⟨0, K'.zero_mem⟩ : K') = 0 := rfl
  rw [this, AddValuation.map_zero]
  exact le_top

theorem add_mem_valuationRingIn {x y : E} (hx : x ∈ InvariantIdeals.valuationRingIn K' μ) (hy : y ∈ InvariantIdeals.valuationRingIn K' μ) :
    x + y ∈ InvariantIdeals.valuationRingIn K' μ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨K'.add_mem hx1 hy1, ?_⟩
  have : (⟨x + y, K'.add_mem hx1 hy1⟩ : K') = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
  rw [this]
  exact le_trans (le_min hx2 hy2) (AddValuation.map_add μ _ _)

theorem mul_mem_valuationRingIn {x y : E} (hx : x ∈ InvariantIdeals.valuationRingIn K' μ) (hy : y ∈ InvariantIdeals.valuationRingIn K' μ) :
    x * y ∈ InvariantIdeals.valuationRingIn K' μ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨K'.mul_mem hx1 hy1, ?_⟩
  have : (⟨x * y, K'.mul_mem hx1 hy1⟩ : K') = ⟨x, hx1⟩ * ⟨y, hy1⟩ := rfl
  rw [this, AddValuation.map_mul]
  exact add_nonneg hx2 hy2

end OmuE

section Bridges

variable {K : IntermediateField k E} {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n}
  {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem hasDerivationLift_of_isStageSystem {Yi : Model k K} {sys : StageSystem K CS n} (h : sys.IsStageSystem K P F X π Yi) :
    HasDerivationLift K F X π sys :=
  h.2.2.2.2.2.2.2.2.1

theorem divisorialDerivationsExpand_of_isStageSystem {Yi : Model k K} {sys : StageSystem K CS n} (h : sys.IsStageSystem K P F X π Yi) :
    DivisorialDerivationsExpand K F X π sys := by
  classical
  intro a μ hμ θ hθ
  have hK : InvariantIdeals.fractionFieldIn (sys.chart K a) =
      IntermediateField.adjoin k ((InvariantIdeals.fractionFieldIn (sys.chart K a) : Set E) ∪ ((∅ : Finset E) : Set E)) := by
    rw [Finset.coe_empty, Set.union_empty, IntermediateField.adjoin_self]
  obtain ⟨L, Yl, c, hc, hθm⟩ :=
    h.2.2.2.2.2.2.2.2.2 a (InvariantIdeals.fractionFieldIn (sys.chart K a)) ∅ (by simp) hK μ hμ θ hθ
  refine ⟨fun j => ∑ l, c l * (sys.datum a).π (Yl l j), ?_, ?_⟩
  · intro j
    refine Finset.sum_induction _ (· ∈ InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn (sys.chart K a)) μ)
      (fun x y hx hy => add_mem_valuationRingIn hx hy) zero_mem_valuationRingIn ?_
    intro l _
    refine mul_mem_valuationRingIn (hc l) (hμ.2.1 _ ?_)
    exact Foliation.AllRanks.Global.Stages.self_le_normE _ (Algebra.subset_adjoin ⟨Yl l j, rfl⟩)
  · intro m
    rw [hθm m]
    simp only [Resolution.DerivationDatum.action, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem pinned_of_isStageChain {Y : Model k K} {S : ResolutionSequence k E K} {sys : ℕ → StageSystem K CS n}
    (h : IsStageChain K P F X π Y S sys) : HasLiftAndDivisorialExpansion K F X π S sys :=
  fun i hi => ⟨hasDerivationLift_of_isStageSystem (h.2.2.2.1 i hi), divisorialDerivationsExpand_of_isStageSystem (h.2.2.2.1 i hi)⟩

end Bridges

theorem finishedGivesGoodCover_of_finalStageConclusionOfLift (Good : CoverGoodness k E) (h : FinalStageConclusionOfLift Good) : FinishedGivesGoodCover Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hfin
  exact h hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch (pinned_of_isStageChain hch) hfin

theorem finishedGivesGoodCover_of_finalChartsGoodNearPrimes_of_finalPointsHaveGoodEtaleCharts (Good : CoverGoodness k E) (hLoc : FinalChartsGoodNearPrimes Good) (hAdm : FinalPointsHaveGoodEtaleCharts Good) : FinishedGivesGoodCover Good :=
  finishedGivesGoodCover_of_finalStageConclusionOfLift Good (finalStageConclusionOfLift_of_charts_points Good hLoc hAdm)

theorem stageChainArbitraryEtaleCharts_of_tangentStableUnderLift (Good : CoverGoodness k E) (h : TangentStableUnderLift Good) : StageChainArbitraryEtaleCharts Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch
  exact h hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch (fun i hi => hasDerivationLift_of_isStageSystem (hch.2.2.2.1 i hi))

theorem initialStageDerivationsLift_goodPP1_of_tangentCombinationOfBasisAllPairs (hS : TangentCombinationOfBasisAllPairs (k := k) (E := E)) :
    InitialStageDerivationsLift (goodFnOfIsGood (k := k) (E := E)) := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP c θ hθ
  exact Foliation.AllRanks.Global.Stages.hasDerivationLift_initialStageSystem K F X π P hP (hS hk hk0 hE K hKE F X π V Y CS hcov P hP) c θ hθ

theorem rootStackResolutionInCharts_goodPP1_of_baseChangeMoveTransformsJoin
    (hBC : BaseChangeMoveTransformsJoin.{u}) :
    RootStackResolutionInCharts k E (goodFnOfIsGood (k := k) (E := E)) :=
  rootStackResolutionInCharts_of_chart_inputs _ presentationSystemExists_holds
    (initialStageSystemExists_of_initialStageDerivationsLift_initialStageLiftsAtDivisorialValuations _ (initialStageDerivationsLift_goodPP1_of_tangentCombinationOfBasisAllPairs tangentCombinationOfBasisAllPairs) DerivationLift.initialStageLiftsAtDivisorialValuations)
    (stageStepExists_of_coverGlueCoarseModel _ existsChartInputCover_holds (chartIdealFamiliesExist _) (Foliation.AllRanks.Global.Stages.chartIdealsGlue_of_etaleDescentOfIdeals _ etaleDescentOfIdeals)
      (coarseIdealExists_of_localCoarseIdealExists _ (localCoarseIdealExists_of_coarseIdealAtConstructedCharts _ (coarseIdealAtConstructedCharts _)) (pullbackIdealQuasiCoherent _) (etaleChartPrimesLieOverPoints _)) normalizedBlowupOpenInModel_holds (nextSystemConstructible_of_zigzagNextStage _ (zigzagNextStage_of_baseChangeMoveTransformsJoin _ hBC))
      (rootChartsAreEtaleCharts _) (nextChartPrimesLieOver _) (nextChartsEtaleOffZ _) existsFibrePrimeOverCentres)
    (finishedGivesGoodCover_of_finalChartsGoodNearPrimes_of_finalPointsHaveGoodEtaleCharts _ (finalChartsGoodNearPrimes_of_finalChartsHaveFreeTangentLocally (finalChartsHaveFreeTangentLocally_of_stageActionTangentFullOffCentre (finalChartsHaveStageActionTangentFullOffCentre_of_etale finalChartsHaveStageActionTangent constructedChartsEtaleOverBaseOffCentre))) (finalPointsHaveGoodEtaleCharts_goodPP1_of_quotientChartAtZ_of_goodNearPrimesPassesToEtaleCharts (quotientChartAtZ_of_quotientChartAtClosedPoints _ (quotientChartAtClosedPoints _)) goodNearPrimesPassesToEtaleCharts_goodPP1)) (stageChainResolutionProperties_holds _) (stageChainArbitraryEtaleCharts_of_tangentStableUnderLift _ (tangentStableUnderLift_of_etale _ (EtaleChartTransfer.tangentStableOnEtaleCharts_of_fibreProductEtaleOverCharts _ (fibreProductEtaleOverCharts_of_tensorPrimeLiesOnTwistComponent_of_etaleDescendsAlongEtale _ tensorPrimeLiesOnTwistComponent etaleDescendsAlongEtale))))

end Foliation.AllRanks.Global.Stages

end
