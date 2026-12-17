import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzLemma
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableBump
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MixedCharacteristicHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrobeniusLiftGaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.RadiusTorsorLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.KunzRegularityLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.KunzRegularityChartChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.PolynomialMonomialDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.LogRegularityOfChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.KrullDimTrdeg
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.TrdegDimensionFormula
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogBlowupPointLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MinimalMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfMonomialSpanContraction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.IntegralClosureOfToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClosingPropertiesOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem finiteNormalization_of_frobeniusLiftBase (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB

theorem existsLiftNearOfMemBallOfSeparated_of_chartPointExtends (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.NearAndDistLeOfChartChangeAnyBase Λ) (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartPointExtendsAlongChartMap.{u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ReductionsToLocalTilt.existsLiftNearOfMemBallOfSeparated_of_chartPointExtends Λ hW hX

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsInvariantChartOfRadiusTorsor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsInvariantChartOfRadiusTorsor Λ p red s t φ := fun hBaseWellBehaved =>
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.existsInvariantChartOfRadiusTorsor_of_finiteNormalization Λ p red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hBaseWellBehaved) hBaseWellBehaved

theorem radiusTorsorBlowupIsLogRegular_of_invariantChart (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.BlowupIsLogRegularOnInvariantChart Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.radiusTorsorBlowupIsLogRegular_of_existsInvariantChart Λ p red s t φ (existsInvariantChartOfRadiusTorsor Λ p red s t φ) hC

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsLiftNearOfMemBallOfSeparated : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ :=
  existsLiftNearOfMemBallOfSeparated_of_chartPointExtends Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.nearAndDistLeOfChartChangeAnyBase_of_kunzRegularity (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.kunzRegularity p) Λ) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension

theorem blowupIsLogRegularOnInvariantChart_of_existsUnramifiedChart (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u})
    (hFE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hUc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ)
    (hCr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionOfFG Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.BlowupIsLogRegularOnInvariantChart Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.blowupIsLogRegularOnInvariantChart_of_chartAxioms Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialIdealIntersectColonPrime Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hB (finiteNormalization_of_frobeniusLiftBase Λ hB)) hCr
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartIsNormalOfAway_of_flatCriterion_of_formallyEtale Λ hL hFE) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartIsLogRegular_of_flatOfFlatModRegularElement (Λ := Λ) hL hFE) hUc
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.deltaAtEqTrdegFormula Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.dimensionInequality Λ)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.deltaAtConstantOverParameterLocus Λ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.deltaSuccOverSimpleTranscendental Λ)

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem radiusTorsorBlowupIsLogRegular_of_existsUnramifiedChart (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u})
    (hFE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hUc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ)
    (hCr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionOfFG Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ :=
  radiusTorsorBlowupIsLogRegular_of_invariantChart Λ p red s t φ (blowupIsLogRegularOnInvariantChart_of_existsUnramifiedChart Λ hB hL hFE hUc hCr)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent
