import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CohenFiniteForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LocalCoordinatesAtClosedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryTubeRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltRealization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrameOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SeparablePolynomialAtClosedPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def GaussPointAndStabilityProperties {m : ℕ} (t : Fin m → Λ) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistsUnique Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointIsHomogeneousValuation Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointPreservesMonomialNorms Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ExistsStableIdealOfSupIdealNorm Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalAtCenterOfStableIdeal Λ ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PulledIdealContainingBoundaryPowerStable Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup Λ t ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm Λ ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GammaPointRestriction.GammaPointRestrictsOfMemBoundaryTube Λ

def BlowupFoundationsAndToricResolution {m : ℕ} (t : Fin m → Λ) : Prop :=
  ChartAxioms Λ ∧ GradingProperties Λ ∧ VarietyProperties Λ ∧ IdealSheafProperties Λ ∧ NormalizedBlowupProperties Λ ∧ ExtensionByClosure Λ ∧ ExtendByClosureMonomial Λ ∧ KrullDomainProperty Λ ∧ NormalizationInvariant Λ ∧ TubeTopologyContinuity Λ ∧ ExistsSeminormPointUnder Λ ∧ ValuativePointProperties Λ ∧
    ModelProperties Λ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def GaussPointStabilityAndGluingProperties : Prop :=
  GaussPointAndStabilityProperties Λ t ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.MonomialIdealExtendsFromOpen Λ t ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ t ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeIsFrameOverBase Λ t ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ ∧
    NormSphereGermGlues Λ p κ red s t φ ∧ BaseGermGlues Λ p κ red s t φ ∧ BaseGermSlices Λ p κ red s t φ

def LogPrincipalizationNearBoundaryOfWindows : Prop :=
  FrobeniusLiftBase Λ p κ red s t φ → GaussPointStabilityAndGluingProperties Λ p κ red s t φ → BlowupFoundationsAndToricResolution Λ t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t → UntiltPointHasSeminorm Λ t → SeminormPointLiftsToUntiltPoint Λ t κ p →
    NormalizationFinite Λ → FiniteNormalization Λ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ → LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ

def EquivariantEmbeddingOfLogPrincipalization : Prop := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial Λ → LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ → ExistsSncStructureNearOfHyperplaneIdealWith Λ p κ red s t φ

def EquivariantResolutionOfWindows : Prop :=
  GaussPointAndStabilityProperties Λ t → BlowupFoundationsAndToricResolution Λ t → UntiltPointHasSeminorm Λ t → SeminormPointLiftsToUntiltPoint Λ t κ p → NormalizationFinite Λ → FiniteNormalization Λ → PolydiscFrobeniusLift.FieldFormallySmoothOverZMod.{u} p → PuncturedSpectrumJacobson.{u} → PolydiscFrobeniusLift.ExistsLocalCoordinatesAtClosedPoint.{u} p →
    PolydiscFrobeniusLift.IndepAtSpreadsToSpecializations.{u} p → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ → LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ →
    ExistsSncStructureNearOfClosedEmbedding Λ p κ red s t φ
end

section
variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]

def LogPrincipalizationNearBoundaryOfWindowsForAllBases : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ),
    LogPrincipalizationNearBoundaryOfWindows Λ p κ red s t φ

def QuasiProjectiveEmbeddingForAllBases : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ),
    ExistsAmbientEmbeddingSameCharts Λ p κ red s t φ

def EquivariantEmbeddingOfLogPrincipalizationForAllBases : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ),
    EquivariantEmbeddingOfLogPrincipalization Λ p κ red s t φ

def EquivariantResolutionOfWindowsForAllBases : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ),
    EquivariantResolutionOfWindows Λ p κ red s t φ
end

section
structure MixedCharResolutionHypotheses (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] : Prop where
  logPrincNearBoundaryWindows : LogPrincipalizationNearBoundaryOfWindowsForAllBases p κ
  equivariantResolutionWindows : EquivariantResolutionOfWindowsForAllBases p κ
  regOpen : PolydiscFrobeniusLift.RegularLocusOpenOfBase.{u} p
  b2 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → GaussPointStabilityAndGluingProperties Λ p κ red s t φ
  windowW : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ
  windowTW : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ
  b0 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t
  toric : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
