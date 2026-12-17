import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogChartTransport
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.RelativeBalls.RelativeZariskiBoundaryChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BlowupModelResidueCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GradedEtalePresentation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.LogChartAlgebra.DimensionFormula
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IntegerChartRank
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorBase
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinInverseIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityForFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerFacets
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupGoodness
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupSequences
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorToroidal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ContractionSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidIdealPower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonSimplicialStratumRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogResolutionOfToricResolution
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MinimalMonomialSupport
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncMonomialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.IntLocalizationToricProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitPart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointLocalCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GoodDescentFromGaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogRegularityBoundaryExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalInSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtensionPrincipalDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPrimeKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtensionRegularityDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorBase.WittVectorInstances
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.RelativeLogChartPairs.TiltLogChartPair
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.RelativeBalls.ZariskiBoundaryChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialChartFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.StableBlowupLiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeChartTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalIn
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TorusInvariantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtendIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadicalIn
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrincipalMaximalIdealStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OrderFunction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HomogeneousDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogChartOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeBoundaryRadical
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncInvariantOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogChartOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LogLiftAlongEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeChartTower
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels


namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftValuation end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftValuation Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow
universe u

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts.existsCompatibleLogLiftCharts_of_liesOverStableBlowup [FaithfulSMul k K] (hZB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tt φb) (hp : B.F.p = p)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ExistsZariskiChartAt k) (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialEqProdChartCoordMulUnit k p κ red sb tt φb)
    (hLL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogLiftAlongEmbeddingExists k) (i : ℕ)
    (hLiesOverStableBlowupAtLevel : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LiesOverStableBlowupAtLevel V tt T i) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsCompatibleLogLiftCharts V tt T i := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.faithfulSMul_field T 0
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.faithfulSMul_field T (i+1)
  have hI : IdealSheafProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hZB
  have hPt : ValuativePointProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hZB
  have hM : ModelProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red eb mm sb tt φb hZB)) hZB
  have hsc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters (T.X' 0).F tt :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hZB) (Fact.out : BoundaryContainsParameters B.F tt) (T.X' 0)
  intro hAC hCy Ψ m Vt hΨ hSΘ hmI hmInv hmMono hVt hDom P hP c' j' τ' hChartLiftP
  let w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hCy P
  have hA'1 : c'.A ≤ w.R := fun a ha => (hChartLiftP.1 a ha).1
  have hA'2 : ∀ f ∈ c'.A, w.v f ≤ 1 := fun f hf => (hChartLiftP.1 f hf).2
  obtain ⟨R', hR'sp, hcR'⟩ := hPt.cen_ex hA'1 hA'2
  have hcu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R' := hcR'
  have hR'V : R' ∈ Vt := c'.sub hR'sp
  have hwπ : idealNorm (T.X' (i+1)).F.X (T.X' (i+1)).F.π w < 1 := hP.2
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.lt_one_of_mem_pullback_of_idealNorm_lt_one (T.X' (i+1)).F w hwπ hcR'
  have h1R' : (1 : T.Kf (i+1)) ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R' := fun h => by
    have := hlt 1 h; rw [w.one] at this; exact lt_irrefl _ this
  obtain ⟨R, hRΘ, hD, hπeq⟩ := hLiesOverStableBlowupAtLevel Ψ m Vt hΨ hSΘ hmI hmInv hmMono hVt hDom R' hR'V h1R'
  have h1R : (1 : T.Kf 0) ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' 0) R := fun h =>
    h1R' (by rw [hπeq]; exact Submodule.subset_span ⟨1, h, map_one _⟩)
  have hmod : (T.X' 0).F.IsBlowupModel (normalizedBlowup (T.X' 0).F.X Ψ) := ⟨Ψ, ⟨hΨ.1, hΨ.2.1, hΨ.2.2.1⟩, rfl⟩
  have hopen : IsOpenSubspace (normalizedBlowup (T.X' 0).F.X Ψ) (normalizedBlowup (T.X' 0).F.X Ψ) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.isOpenSubspace_self (hM.var hmod).1
  have hp0 : (T.X' 0).F.p = p := by rw [(T.X' 0).pEq, hp]
  obtain ⟨c, hRc, -⟩ := hZ p κ red eb mm sb tt φb hZB (T.Kf 0) 0 (T.X' 0).F _ _ R hp0 hsc0 hopen hRΘ
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SncPrincipalDomination.exists_dominates_of_isStrictNormalCrossingsPrincipal (T.X' 0).F (hSΘ R hRΘ)) (hSΘ R hRΘ) h1R
  set ι := baseEmbedding T (i+1) with hι
  have hcAR' : ∀ a ∈ c.A, ι a ∈ R' := fun a ha => hD.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hRc ha)
  have hπsub : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R' ⊆ spanIn R' {ι (((∏ l, c.xA l ^ c.C.α l : c.A)) : T.Kf 0)} := by
    rw [hπeq]
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.spanIn_subset_spanIn ?_
    rintro _ ⟨f, hf, rfl⟩
    change f ∈ pullback (T.X' 0).F.X (T.X' 0).F.π R at hf
    rw [c.pi R hRc] at hf
    obtain ⟨r, hr⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_spanIn_singleton.1 hf
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_spanIn_singleton.2 ⟨⟨ι r, hD.1 r.2⟩, ?_⟩
    rw [← hr, map_mul]
  obtain ⟨-, -, hsncVt, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DominatedSncLocus.isSncInvariantOpen_of_isChainDomain V (some B.N) (T.X' (i+1)) Vt hDom
  obtain ⟨⟨hPX, hP1, -, -⟩, -⟩ := hP
  obtain ⟨R0, hR0X, hdom0⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SncPrincipalDomination.exists_dominates_of_isStrictNormalCrossingsPrincipal (T.X' (i+1)).F (hsncVt R' hR'V)
  have hx'pos : 0 < P.seminorm (((∏ l, c'.xA l ^ c'.C.α l : c'.A)) : T.Kf (i+1)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftValuation.valuation_generator_pos hI (T.X' (i+1)).F hcu hR0X hdom0 hPX hP1 (fun x y hx hy => w.mul x hx y hy) w.one w.nonneg
      (c'.pi R' hR'sp) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hR'sp (Subtype.prop _))
  have hx'mem : (((∏ l, c'.xA l ^ c'.C.α l : c'.A)) : T.Kf (i+1)) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R' := by
    rw [c'.pi R' hR'sp]; exact Submodule.subset_span rfl
  have hv0 : P.seminorm 0 = 0 := (w.supp 0 (w.R.zero_mem)).2 (fun h => h.2.1 rfl)
  have hmon : ∀ i0 ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (u : T.Kf (i+1)), u ∈ R' ∧ IsUnitIn R' u ∧
      (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ι ((c.xA i0 : c.A) : T.Kf 0) = (∏ l, ((c'.xA l : c'.A) : T.Kf (i+1)) ^ a l) * u := by
    intro i0 hi
    obtain ⟨y, hyA, hxy⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftValuation.exists_monomial_eq_logCoordinate_mul c hi
    have hxiR' : ι ((c.xA i0 : c.A) : T.Kf 0) ∈ R' := hcAR' _ (c.xA i0).2
    have hsub : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R' ⊆ spanIn R' {ι ((c.xA i0 : c.A) : T.Kf 0)} := by
      refine hπsub.trans ?_
      rw [hxy, map_mul]
      exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.spanIn_singleton_mul_subset (hcAR' _ hyA)
    have hxi0 : ι ((c.xA i0 : c.A) : T.Kf 0) ≠ 0 := by
      intro h0
      obtain ⟨r, -, hr⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton (hsub hx'mem)
      rw [h0, mul_zero] at hr
      rw [hr, hv0] at hx'pos; exact lt_irrefl _ hx'pos
    have hmono : ι ((c.xA i0 : c.A) : T.Kf 0) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) R' :=
      ⟨hxiR', hxi0, fun f hf => ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.spanIn_subset_of_subset (Set.singleton_subset_iff.2 hxiR') (hsub hf), 1,
        by rw [pow_one]; exact hsub hf⟩⟩
    exact hCM hZB (T.Kf (i+1)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) Vt c' R' hR'sp h1R' _ hmono
  obtain ⟨c'', L, hR''sp, hAle, hσ⟩ := hLL (T.Kf 0) (T.Kf (i+1)) ι 0 (i+1) (T.X' 0).F (T.X' (i+1)).F p _ Vt
    c c' R R' hRc hR'sp hD hcAR' h1R' hπeq hmon
  have hpi'' : pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π R' = spanIn R' {(((∏ l, c''.xA l ^ c''.C.α l : c''.A)) : T.Kf (i+1))} :=
    c''.pi R' hR''sp
  have hm''R : (((∏ l, c''.xA l ^ c''.C.α l : c''.A)) : T.Kf (i+1)) ∈ R' :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hR''sp (Subtype.prop _)
  have hpos'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftValuation.valuation_generator_pos hI (T.X' (i+1)).F hcu hR0X hdom0 hPX hP1 (fun x y hx hy => w.mul x hx y hy)
    w.one w.nonneg hpi'' hm''R
  have hlt'' : P.seminorm (((∏ l, c''.xA l ^ c''.C.α l : c''.A)) : T.Kf (i+1)) < 1 := (hcu.2 _ hm''R).2.2 fun hu => h1R' (by
    show (1 : T.Kf (i+1)) ∈ pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π R'
    rw [hpi'']
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.2 ⟨_, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩)
  obtain ⟨j'', τ'', hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.exists_isChartLift_of_pos_of_lt_one Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hAC hCy c'' P R' hcu hR''sp hpos'' hlt''
  exact ⟨c, c'', L, j'', τ'', hAle, hσ, hl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts
