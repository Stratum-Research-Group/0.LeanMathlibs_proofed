import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionAtEveryLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncStableIdealPrincipalizing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.DominationConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeTowerFiniteTrdeg
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormContinuity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallLemmaForJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartLiftThroughLogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallIndependenceOfModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeTowerRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncStableIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeTowerBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupCenterOfOpenLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace AllBasesReduction
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem equivariantBlowupAtAllLevels_of_toric (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t) (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup Λ) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.StableExtensionAtLevel.HasStableStepAtEveryLevel Λ p κ red s t φ := by
  intro hB
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hPS := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeTowerExtension.isSeenMonomiallyTransfers_of_logRegularLocusOpen hB hFN hT.existsPersistentMinimalExpansion hT.goodOpen
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.hasStableStepAtEveryLevel Λ p κ red s t φ hFN hTP hT.goodOpen hT.isLogBlowupTransOfGoodOverBase hPS hE hA hBb hB

theorem equivariantBlowupAtSuccLevels_of_toric (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t) (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup Λ) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogBlowupConditionAllLevels Λ p κ red s t φ := by
  intro hR K _ _ _ O _ _ _ V B T hX hGV hB i
  exact equivariantBlowupAtAllLevels_of_toric Λ p κ red s t φ hT hTP hE hA hBb hR K O V B T hX hGV hB (i+1)

theorem pointFamilyOnAllBases_of_equivariantBlowup (hPF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermHasFamilyExtension Λ p κ red s t φ) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t)
    (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup Λ) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsSncStableIdealPrincipalizingOnAllBases Λ p κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.existsSncStableIdealPrincipalizingOnAllBases_of_family Λ p κ red s t φ hPF
    (fun hR K _ _ _ O _ _ _ V B T hX hGV hB => equivariantBlowupAtAllLevels_of_toric Λ p κ red s t φ hT hTP hE hA hBb hR K O V B T hX hGV hB 0)

theorem domainAssumptionsOnAllBases_of_toric (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup Λ) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTowerRegularityHypotheses Λ p κ red s t φ := by
  intro hR K _ _ _ O _ _ _ V B T hX hGV hB
  have : Fact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F t) := ⟨hB.2.1⟩
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.cubeTower_finiteTrdeg T, fun i => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.dominationConditions_of_frobeniusLiftBase Λ p κ red s t φ hT.goodOpen hA hBb hR K O V B T hX hGV hB i
  have hTubeCont := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.tubeTopologyContinuity_of_frobeniusLiftBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.FrobeniusLiftBase.normalizationFinite_of_frobeniusLiftBase hR) hR
  exact ⟨h1, h2, h3, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.jacobianNormContinuous_of_tubeTopologyContinuity V T hTubeCont i⟩

theorem separatedBallConditionAtAllLevels_of_existsLiftNear (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V t B T → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsGoodPerfectValuation Λ p κ t V B →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase Λ p t B → ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.BallLemmaForJacobian V t (T.X' i).F := by
  intro hR K _ _ _ O _ _ _ V B T _ _ _ i
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.FrobeniusLiftBase.faithfulSMul_cubeTowerField T i
  have hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.FrobeniusLiftBase.normalizationFinite_of_frobeniusLiftBase hR
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase hNF hR
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ballLemmaForJacobian_of_ballIndependentOfChartOnSncOpen V (T.X' i).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ballIndependentOfChartOnSncOpen_of_modelProperties V (T.X' i).F hM hBR)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.liftThroughLogLiftIsChartLift_of_chartAxioms V (T.X' i).F hM (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hR))
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.inUnitBallOfInChartBall_of_monomialEqProdChartCoordMulUnit V (T.X' i).F hR (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hR)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.monomialEqProdChartCoordMulUnit Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime Λ)))

end AllBasesReduction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
