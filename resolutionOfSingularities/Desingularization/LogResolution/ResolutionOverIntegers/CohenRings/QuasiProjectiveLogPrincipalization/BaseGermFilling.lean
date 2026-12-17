import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MixedCharResolutionOfToricHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ToricFillingOnAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BlowupDescentOfToricCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BlockConditionsOverFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ZariskiChartRank
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianBoundsOverStableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianIdealWithNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallCoordinatesOfVanishing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BelowConditionOfEmbeddingTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ExistenceOfLogLiftAlongEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.FrobeniusLiftFamilyExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorOrderProperty
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallPropertyOfZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpread
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartRank
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermFilling
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem baseGermFills_of_frobeniusLiftBase (hSp : FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hB2 : FrobeniusLiftBase Λ p κ red s t φ → GaussPointStabilityAndGluingProperties Λ p κ red s t φ)
    (hTor : FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ)
    (hW : WindowPropositionWithoutLevelIdeals Λ p κ red s t φ)
    (hBV : FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u)
      [CommRing O] [CharP O p] [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
      (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V t B T → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsGoodPerfectValuation Λ p κ t V B → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase Λ p t B →
      ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.EqZeroOfVanishesOnBall V (T.X' i).F)
 :
    BaseGermFills Λ p κ red s t φ := by
  intro hB
  have hFN : FiniteNormalization Λ := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN
  have hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricClosingProperties_of_flatSpread hB (hSp hB)
  have hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricPrincipalizationOfGoodOverBase_of_flatSpread hB (hSp hB)
  have hB0 : BlowupFoundationsAndToricResolution Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.blowupFoundationsAndToricResolution_of_flatSpread hB (hSp hB)
  have hExistsToricChartOfPrincipal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.existsToricChartOfPrincipal_of_flatSpread (hSp hB)
  have hTr := hTor hB
  have hBaseConds := hB2 hB
  have hZA : OrderReductionOnBalls.ExistsZariskiChartAt Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsZariskiChartAt Λ
  have hRS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ := LogPrincipalizationNearBoundary.existsLiftNearOfMemBallOfSeparated Λ
  have hPB : BaseGermHasFamilyExtension Λ p κ red s t φ := by
    obtain ⟨⟨-, -, -, -, -, hLa, -, hD3, hES, hA, hD2, -⟩, -, hEQ, -, hEquivClosedUnderBlowup, -, -, -⟩ := hBaseConds
    exact LogPrincipalizationNearBoundary.baseGermHasFamilyExtension_of_toricClosingProperties Λ p κ red s t φ hFN hB0 hT hLa hA hEquivClosedUnderBlowup hES hD2 hEQ hD3 hW hTr
      (LogPrincipalizationNearBoundary.seenMonomiallyOfCommonOpen_of_toricClosingProperties Λ p κ red s t φ hB hFN hT) hZA (LogPrincipalizationNearBoundary.existsLogLiftAtBoundaryPoint Λ) hRS
  have hD2n : TorusQuotientNormalizedBlowupIsLogRegular Λ p κ red s t φ := fun hB' =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientLogRegularity.torusQuotientNormalizedBlowupIsLogRegular_of_radiusTorsor Λ p κ red s t φ hFN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.baseDescent_of_frobeniusLiftBase Λ hB' hFN) hTr hB'
  have H := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.fillingHypotheses_of_frobeniusLiftBase Λ p κ red s t φ hB hBaseConds hB0 hT hNF hW hPB hD2n
  have hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsStrictChartWithDimension Λ
  have hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DefiningEquationQuotient.zariskiChartRankAtCenterPoints Λ
  have h5 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.BallCoordinates.ballCoordinatesExist_of_eqZeroOfVanishesOnBall Λ p κ red s t φ hZ hBV
  have h2a : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianConditionOfPrincipalBoundary Λ p κ red s t φ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.jacobianConditionOfPrincipalBoundary_of_ballCoordinates Λ p κ red s t φ hZ hRk h5
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.jacobianConditionOnAllBases_of_principalBoundary Λ p κ red s t φ h2a
  have h3 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction.smallDefectOnAllBases_of_zariskiChartRank Λ p κ red s t φ hZ hRk h2 h5 hRS H.existsUniqueGaussPoint H.gaussPointHomogeneousValuation H.existsStableIdealOfSupNorm H.principalAtCenterOfStableIdeal
    H.pfam hT hTP H.extStable H.isEquivariantOfStableOnBlowup H.equivClosedUnderMonomialBlowup
  have hgl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction.jacobianBoundInputsOnAllBases_of_liesOverStableBlowup Λ p κ red s t φ H.existsUniqueGaussPoint H.gaussPointPreservesNorms H.levelClassesCompact H.gamResZ hRS hZA
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogLiftAlongEmbedding.logLiftAlongEmbeddingExists Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.LogLiftEmbedding.belowCondition_of_frobeniusLiftBase Λ p κ red s t φ)
  have h4 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction.jacobianNormLowerBoundOnAllBases_of_ballCoordinates Λ p κ red s t φ hZ hRk h2 h5 hgl
  have hBlowupDescentAllBases := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AllBasesReduction.blowupDescentOnAllBases_of_toricChartExists Λ p κ red s t φ H hT hTP hExistsToricChartOfPrincipal hTr
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.fillingOnAllBases_of_toric Λ p κ red s t φ H hT hTP h2a h3 h4 hBlowupDescentAllBases hB

theorem orderBound_of_frobeniusLiftBase (hSp : FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hC : FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.IdealMonomialOnTorsorResolutionOfWideWindow Λ p κ red s t φ := by
  intro hB
  have hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricClosingProperties_of_flatSpread hB (hSp hB)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusTorsorOrderProperty_of_ballChart Λ p κ red s t φ (hC hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ballPropertyOfOrderPremises_of_existsZariskiChartAt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsZariskiChartAt Λ)) hT.exists_monomial_admissibleIdeal hT.radiusTorsorOfIdeals_isLogRegular hB
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermFilling
