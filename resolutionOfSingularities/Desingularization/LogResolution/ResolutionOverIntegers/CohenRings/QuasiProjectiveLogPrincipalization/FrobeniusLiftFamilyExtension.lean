import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FrameFamilyPropertyOfBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.KunzRegularityChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialNormOnUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ConstNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogChartOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ConstNormOnBallOfSubset
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UniformLiftToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallPropertiesOfZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveCube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOpenModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem monomialEqProdChartCoordMulUnit : MonomialEqProdChartCoordMulUnit Λ p κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.monomialEqProdChartCoordMulUnit Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime Λ)

theorem monomialNormLeSupOnUnitBall_of_existsZariskiChartAt (hFN : FiniteNormalization Λ) (hZ : ExistsZariskiChartAt Λ) : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall Λ p κ red s t φ :=
  monomialNormLeSupOnUnitBall_of_existsChartWithBallPoints Λ p κ red s t φ
    (ChartWithBallPoints.existsChartWithBallPoints_of_kunzRegularity Λ p κ red s t φ hFN (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.kunzRegularity p) hZ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension) hFN

theorem torsorAxiom_of_frobeniusLiftBase (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToRadiusTorsor_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (krullDomainProperty_of_frobeniusLiftBase hB) hNF
    (normalizationInvariant_of_frobeniusLiftBase hNF hB) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToOpenModel_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB))

theorem cubeAxiom_of_frobeniusLiftBase (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToCube Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToCube_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB)

theorem normSphereGermHasLeaflessFamilyExtension_of_toric (hFN : FiniteNormalization Λ) (hB0 : BlowupFoundationsAndToricResolution Λ t) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t) (hOf : SeminormPointLiftsToUntiltPoint Λ t κ p)
    (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ t) (hD3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup Λ t) (hTW : TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ)
    (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ) (hZ : ExistsZariskiChartAt Λ) (hLL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsLogLiftAtBoundaryPoint Λ)
    (hRS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : NormSphereGermHasLeaflessFamilyExtension Λ p κ red s t φ := by
  intro hB
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN
  have hCM := monomialEqProdChartCoordMulUnit Λ p κ red s t φ
  exact frameFamilyProperty_of_ballAndLogChart hFN hT.goodOpen hB0.2.2.2.2.2.2.2.2.2.2.2.2.2 hT.exists_monomial_admissibleIdeal hT.isLogBlowupTransOfGoodOverBase hT.radiusTorsorOfIdeals_isLogRegular
    hT.radiusTorsorI hT.existsMinimalMonomialExpansion hT.minimalExpansionPersists hOf hEQ hD3 hTor hTW (torsorAxiom_of_frobeniusLiftBase Λ p κ red s t φ hNF hB)
    (monomialNormLeSupOnUnitBall_of_existsZariskiChartAt Λ p κ red s t φ hFN hZ) hCM hZ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hRS
    (fun K _ _ _ j F O _ _ _ Vp hOP => ⟨EvaluationAtCenter.inUnitBallOfConstNormOnBall_of_modelProperties Vp t F (valuativePointProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB),
      logChart_of_frobeniusLiftBase Vp F hOP.1 hOP.2.1 hOP.2.2.1 hZ hLL Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hCM⟩) hB

theorem baseGermHasFamilyExtension_of_toricClosingProperties (hFN : FiniteNormalization Λ) (hB0 : BlowupFoundationsAndToricResolution Λ t) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t)
    (hLa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup Λ) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm Λ) (hLb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ)
    (hD2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor Λ) (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ t) (hD3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup Λ t)
    (hW : WindowPropositionWithoutLevelIdeals Λ p κ red s t φ) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ) (hSeenMonomially : SeenMonomiallyOfCommonOpen Λ t)
    (hZ : ExistsZariskiChartAt Λ) (hLL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsLogLiftAtBoundaryPoint Λ) (hRS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) :
    BaseGermHasFamilyExtension Λ p κ red s t φ := by
  intro hB
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN
  have hCM := monomialEqProdChartCoordMulUnit Λ p κ red s t φ
  have hBI : BallProperties Λ p κ red s t φ := ballProperties_of_existsZariskiChartAt Λ p κ red s t φ hZ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hCM parameters_lt_one hRS
    (fun hB' K _ _ _ j F hp hsc _ O _ _ _ Vp => ⟨EvaluationAtCenter.inUnitBallOfConstNormOnBall_of_modelProperties Vp t F (valuativePointProperties_of_frobeniusLiftBase hB') (modelProperties_of_frobeniusLiftBase hNF hB'),
      logChart_of_frobeniusLiftBase Vp F hB' hp hsc hZ hLL Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hCM⟩)
  exact frameFamilyProperty_of_ballProperties hFN hT.goodOpen hB0.2.2.2.2.2.2.2.2.2.2.2.2.2 hT.exists_monomial_admissibleIdeal hT.isLogBlowupTransOfGoodOverBase hT.radiusTorsorOfIdeals_isLogRegular
    hT.radiusTorsorI hT.existsMinimalMonomialExpansion hT.minimalExpansionPersists hT.sncOpen hT.sncNbhd hLa (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.isEquivariantOfStableOnEquivariantBlowup_of_openMoves Λ hA) hLb hE hD2 hEQ hD3 hTor
    hSeenMonomially hW (cubeAxiom_of_frobeniusLiftBase Λ p κ red s t φ hNF hB) (torsorAxiom_of_frobeniusLiftBase Λ p κ red s t φ hNF hB) (monomialNormLeSupOnUnitBall_of_existsZariskiChartAt Λ p κ red s t φ hFN hZ) hCM hZ
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hRS hBI (RadiusTorsorExistence.existsUniformLiftToRadiusTorsor_of_frobeniusLiftBase hB)
    (fun hB' O _ _ _ V _ K _ _ _ j F _ _ _ => EvaluationAtCenter.inUnitBallOfConstNormOnBallOfSubset_of_model V t F (valuativePointProperties_of_frobeniusLiftBase hB') (modelProperties_of_frobeniusLiftBase hNF hB')) hB
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundary
