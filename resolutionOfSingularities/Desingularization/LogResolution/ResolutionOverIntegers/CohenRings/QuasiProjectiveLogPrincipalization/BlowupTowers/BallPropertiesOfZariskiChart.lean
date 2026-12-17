import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ClosedRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerLevelConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SelfLiftOfChartPointExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem ballProperties_of_existsZariskiChartAt (hZ : ExistsZariskiChartAt k) (hX : ChartPointExtendsAlongChartMap.{u})
    (hCM : MonomialEqProdChartCoordMulUnit k p κ red sb tb φ) (hT : RadiusIdealNormLtOne k tb) (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hBallProperties : FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j),
      F.p = p → BoundaryContainsParameters F tb → (∀ R ∈ F.X, IsPrincipalAt F.π R) →
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), InUnitBallOfConstNormOnBall Vp tb F ∧ ExistsLogLiftChartPair Vp tb F) :
    BallProperties k p κ red sb tb φ := by
  intro hD K _ _ _ j F hp hsc hπ O _ _ _ Vp _ _ om eqv
  have := hasBoundaryVariety_of_frobeniusLiftBase hD
  obtain ⟨hBallChart, hL⟩ := hBallProperties hD K j F hp hsc hπ O Vp
  have hSL := existsChartLiftAtCenter_of_chartPointExtendsAlongChartMap (κ := κ) (red := red) (s := sb) (t := tb) (φ := φ) hZ hX Vp F
  have hsb := memOwnClosedRadiusBall_of_existsChartLiftAtCenter hD F hp hsc hSL eqv
  have hBall := unitBallEqChartBallOne_of_existsChartLiftAtCenter hD hX F hp hsc hCM hSL
  exact ⟨schwarzLemmaOnRadiusBall_of_radiusIdealNormLtOne tb HasBoundaryVarietyAxioms.model hT F eqv, hsb,
    constancyPreservedByTowerLevel_of_ballComparison F om eqv (ballComparisonForStableModel_of_inUnitBallOfConstNormOnBall F om eqv hBallChart hL hBR) (existsTubePointSameCoherentNormsInUnitBall_of_properties tb Vp F eqv HasBoundaryVarietyAxioms.var HasBoundaryVarietyAxioms.valuation_point HasBoundaryVarietyAxioms.model)
      (closedRadiusBallSubsetUnitBall_of_frobeniusLiftBase hD hCM F eqv) (unitBallTrans_of_normalizedBlowupIsVariety Vp tb F eqv HasBoundaryVarietyAxioms.normalizedBlowupIsVariety) hBall hsb hBallChart,
    hBall, hBallChart, blowupBallSubsetBallBelowOne_of_existsLogLiftChartPair Vp F hL hBR⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
