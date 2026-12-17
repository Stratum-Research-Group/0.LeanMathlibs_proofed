import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BlowupDescentOfToricTorsors
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UnitBallLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.EquivariantBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ConstantCubeVariableNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RestrictionCenteredInCubeDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorPointDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricCubeChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricTorsorChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.PullUpConditionOfToric
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartPairOverTorsorBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.FrobeniusLiftFamilyExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FiniteNormalizationCase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalTiltExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndToricLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CubeChartToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RadiusTorsorChartToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NormalizedBlowupChartToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartMonomialFactorization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem blowupDescentOnAllBases_of_toricChartExists (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.FillingHypotheses Λ p κ red s t φ) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t)
    (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ)
    (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeInterpolatingIdealExistsOnAllBases Λ p κ red s t φ := by
  intro hR
  have := hR.isDomain
  have := hR.isNoetherianRing_of_frobeniusLiftBase
  have := hR.charZero
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hR
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hR hFN
  have : Fact (NormalizationFinite Λ) := ⟨hNF⟩
  have hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartBaseChange_of_isLocalRing
  have hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties Λ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
  refine blowupDescentOnAllBases_of_upBall_of_toricTorsors Λ p κ red s t φ H hT hTor
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.cubeHasQuasiProjectiveSections_of_passesToCube Λ (LogPrincipalizationNearBoundary.cubeAxiom_of_frobeniusLiftBase Λ p κ red s t φ hNF hR))
    (LogPrincipalizationNearBoundary.monomialNormLeSupOnUnitBall_of_existsZariskiChartAt Λ p κ red s t φ hFN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsZariskiChartAt Λ))
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ReductionsToLocalTilt.goodLocusEquivariant_of_localTiltExists Λ hR (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LocalTiltPresentation.localTiltExists Λ) hE hToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u})
    (equivariantBlowupOverBase_of_toric Λ p κ red s t φ hT hTP H.extStable H.isEquivariantOfStableOnBlowup H.equivClosedUnderMonomialBlowup) ?_ ?_ ?_ hR
  · intro hR K _ _ _ O _ _ _ V B T _ _ hBO i
    exact CubeTorsorLogResolution.RadiusTorsorFrameConditions.pullUpCondition_radiusTorsor_of_toric V T i hR hT hBO
  · intro hR K _ _ _ O _ _ _ V B T _ _ hBO i
    exact CubeTorsorLogResolution.TorsorBlowupChartConstruction.chartPairOverTorsorBlowupExists_of_frobeniusLiftBase V T i hR hBO (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsStrictChartWithDimension Λ) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension
      (OrderReductionOnBalls.monomialEqProdChartCoordMulUnit Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime Λ))
  · intro hR K _ _ _ O _ _ _ V B T _ _ hBO i
    have : Fact (BoundaryContainsParameters B.F t) := ⟨hBO.2.1⟩
    exact ⟨CubeTorsorLogResolution.LocalToricForm.unitBallLiftsToRadiusTorsor_of_frobeniusLiftBase hR hBO.2.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.localToricFormOfNormalizedBlowupChart_of_toricChart hR hE hToricBaseChange hM)
      (CubeTorsorLogResolution.LocallyToricLogBlowups.restrictionCentredInCubeDomain_of_logBlowupOfTorsorLiesOverTorsor V T i CubeTorsorLogResolution.RadiusTorsorPointDescent.radiusTorsorPointDescends)
      (CubeTorsorLogResolution.LocalToricForm.cubeChartPointIsLocallyToric_of_isAdmissibleBase hR hT (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.cubeChartIsLocalToricFormAtBoundary_of_toricChart hR hE hToricBaseChange hM) hBO)
      (CubeTorsorLogResolution.TorsorChartToricForm.torsorChartPointIsLocallyToric hR (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.radiusTorsorChartIsLocalToricFormAtBoundary_of_toricChart hR hE Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartIsLogRegular_via_flatCriteria hToricBaseChange hM) hBO),
      CubeTorsorLogResolution.CenteredRestriction.cubeVariableAndBoundaryNormsConstant_of_frobeniusLiftBase V T i hR⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction
