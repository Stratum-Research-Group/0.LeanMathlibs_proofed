import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceOfChartLift
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

theorem existsCorrespondingLiftOnSecondChart : ExistsCorrespondingLiftOnSecondChart.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ red mt t KV _ _ _ l FV TD ek CD CD' φ φ' hAC hB hπ hπ' hag hφ0 hφ1
    τ P j hτ hL hC τ' hτ'
  obtain ⟨j0, hj0⟩ := exists_isChartLift_of_corresponds TD CD.D CD'.D CD.mem CD'.mem CD'.g CD'.hb CD'.hb_ne CD.hR CD'.hR
    CD.hRb CD'.hRb CD'.hκ φ φ' hag hφ1 τ P j hτ hL hC hAC hB
  refine ⟨j0, hj0, ?_⟩
  exact corresponds_of_isChartLift TD CD.D CD'.D CD.mem CD'.mem CD'.g CD'.hb CD'.g_ne CD'.hb_ne CD.hR CD'.hR
    CD.hRb CD'.hRb CD'.hκ φ φ' hag hπ hπ' hφ0 hφ1 τ P j hτ hL hC τ' hτ' j0 hj0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift
