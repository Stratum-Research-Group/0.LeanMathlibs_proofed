import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MixedCharToricHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationNearBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorAtNextLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointStabilityAndGluing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularTorusQuotientBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrobeniusLiftBaseDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisSpreadsOut
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatPAdicLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularOfFlatFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularLocusOpenness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalTiltExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicCompletionRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndToricLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.LiftedNormChartSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RelativelyPerfectFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FormallyEtaleModNilpotent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LowerBoundAtUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem toricChartExists_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.existsToricChartOfPrincipal_of_flatSpread_of_adicCompletion (Λ := Λ) (hI.ltSpread Λ red e m s t φ hB) hI.flatPLiftTor hI.complRelPerf

theorem toricClosingProperties_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricClosingProperties_of_flatSpread_of_adicCompletion hB (hI.ltSpread Λ red e m s t φ hB) hI.flatPLiftTor hI.complRelPerf
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartBaseChange Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
      (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} p) hI.complRelPerf Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u})
    (hI.tChartBaseC Λ red e m s t φ hB)

theorem toricResolution_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricPrincipalizationOfGoodOverBase_of_flatSpread_of_adicCompletion hB (hI.ltSpread Λ red e m s t φ hB) hI.flatPLiftTor hI.complRelPerf
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartBaseChange Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
      (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} p) hI.complRelPerf Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u})
    (hI.tChartBaseC Λ red e m s t φ hB)

theorem chartExists_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartOfNatCastNeZero Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsStrictChartOfNatCastNeZero_of_pBasisSpreadsOut (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatPAdicLiftExists p) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LocalTiltPresentation.localTiltExists Λ)
    (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisOfRegularLocalRing p) (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisSpreadsOut p)

theorem radiusTorsorBlowupIsLogRegular_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ :=
  LogPrincipalizationNearBoundary.radiusTorsorBlowupIsLogRegular_of_frobeniusLiftBase Λ p κ red s t φ hB Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
    (hI.exists_unramifiedChart Λ red e m s t φ hB) (hI.tChartCrit Λ red e m s t φ hB)

theorem torusQuotientNormalizedBlowupIsLogRegular_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) : TorusQuotientNormalizedBlowupIsLogRegular Λ p κ red s t φ := fun hB =>
  have hFN : FiniteNormalization Λ := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientLogRegularity.torusQuotientNormalizedBlowupIsLogRegular_of_radiusTorsor Λ p κ red s t φ hFN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.baseDescent_of_frobeniusLiftBase Λ hB hFN)
    (radiusTorsorBlowupIsLogRegular_of_toricHypotheses Λ p κ red s t φ hI hB) hB

theorem equivariantResolutionOfWindows_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) : EquivariantResolutionOfWindows Λ p κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows.equivariantResolutionOfWindows_of_wideWindow Λ p κ red s t φ (chartExists_of_toricHypotheses Λ p κ red s t φ hI)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.WedgeNormLowerBound.lowerBoundAtUntiltPoint Λ p κ red s t φ) (hI.idealMonomialOnWideWindow Λ red e m s t φ)
    (toricClosingProperties_of_toricHypotheses Λ p κ red s t φ hI)
    (torusQuotientNormalizedBlowupIsLogRegular_of_toricHypotheses Λ p κ red s t φ hI)

theorem logPrincipalizationNearBoundaryOfWindows_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) : LogPrincipalizationNearBoundaryOfWindows Λ p κ red s t φ := by
  intro hB hBaseConds hB0 hT hTo hOf hNF hFN hW hTW
  exact LogPrincipalizationNearBoundary.logPrincipalizationNearBoundary_of_toricChartProperties Λ p κ red s t φ (toricChartExists_of_toricHypotheses Λ p κ red s t φ hI hB)
    (LogPrincipalizationNearBoundary.toricChartMonomialProperties Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u})
    (LogPrincipalizationNearBoundary.toricChartGaussNormSupermultiplicative Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u})
    (radiusTorsorBlowupIsLogRegular_of_toricHypotheses Λ p κ red s t φ hI hB)
    (LogPrincipalizationNearBoundary.existsZariskiChartAt Λ (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatPAdicLiftExists p) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LocalTiltPresentation.localTiltExists Λ)
      (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisOfRegularLocalRing p) (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisSpreadsOut p))
    (LogPrincipalizationNearBoundary.existsLogLiftAtBoundaryPoint Λ) (LogPrincipalizationNearBoundary.existsLiftNearOfMemBallOfSeparated Λ) (LogPrincipalizationNearBoundary.seenMonomiallyOfCommonOpen_of_toricClosingProperties Λ p κ red s t φ hB hFN hT)
    (hI.fillB Λ red e m s t φ) hB hBaseConds hB0 hT hTo hOf hNF hFN hW hTW

theorem gaussPointStabilityAndGluingProperties_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : GaussPointStabilityAndGluingProperties Λ p κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent.gaussPointStabilityAndGluingProperties_of_baseChangeRelations Λ p κ red s t φ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LocalTiltPresentation.localTiltExists Λ)
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u} (toricChartExists_of_toricHypotheses Λ p κ red s t φ hI hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartBaseChange Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
      (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} p) hI.complRelPerf Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u})
    (hI.tChartBaseC Λ red e m s t φ hB) (hI.frobeniusLiftBaseProperty Λ red e m s t φ hB)
    (hI.tChartCrit Λ red e m s t φ hB) (hI.exists_unramifiedChart Λ red e m s t φ hB)
end

section
variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]

theorem mixedCharResolutionHypotheses_of_toricHypotheses (hI : MixedCharResolutionToricHypotheses p κ) : MixedCharResolutionHypotheses p κ where
  logPrincNearBoundaryWindows := fun Λ _ _ red _ _ s t φ => logPrincipalizationNearBoundaryOfWindows_of_toricHypotheses Λ p κ red s t φ hI
  equivariantResolutionWindows := fun Λ _ _ red _ _ s t φ => equivariantResolutionOfWindows_of_toricHypotheses Λ p κ red s t φ hI
  regOpen := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularLocusOpenOfBase p
  b2 := fun Λ _ _ red _ _ s t φ hB => gaussPointStabilityAndGluingProperties_of_toricHypotheses Λ p κ red s t φ hI hB
  windowW := hI.windowW
  windowTW := hI.windowTW
  b0 := fun Λ _ _ red _ _ s t φ hB => toricResolution_of_toricHypotheses Λ p κ red s t φ hI hB
  toric := fun Λ _ _ red _ _ s t φ hB => toricClosingProperties_of_toricHypotheses Λ p κ red s t φ hI hB
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricHypotheses
