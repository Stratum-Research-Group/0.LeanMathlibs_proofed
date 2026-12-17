import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.DescentOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantClosedUnderBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrobeniusLiftTorusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.TorusQuotientLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SncLogResolutionReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClosingPropertiesOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPairOfLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartFaceIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.GaussNormSupermultiplicativity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatDimensionFormula
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RadiusTorsorLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularityOfCube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MinimalMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.IntegralClosureOfToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.LogRegularityOfChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.KrullDimTrdeg
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.TrdegDimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

section

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem finiteNormalization_at_frobeniusLiftBase (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB

theorem normalizationIsFinite_of_frobeniusLiftBase (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ (finiteNormalization_at_frobeniusLiftBase Λ hB)

theorem overCube_of_logRegularOfCube (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hCG : LogRegularOfCube Λ t) : CubeIsFrameOverBase Λ t :=
  cubeIsFrameOverBase_of_existsCubeFrame Λ hB (finiteNormalization_at_frobeniusLiftBase Λ hB) (LogResolutionFromFiniteNormalization.existsCubeFrame_of_normalizationFinite (normalizationIsFinite_of_frobeniusLiftBase Λ hB) hB hCG)

end

section

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice in
theorem descentInputs_of_radiusTorsorIsLogRegular (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hCh : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hMin : ForallFrobeniusLiftBase Λ fun _ t => ExistsMinimalMonomialExpansion Λ t) (hCM : ForallFrobeniusLiftBase Λ fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t)
    (hTG : ForallFrobeniusLiftBase Λ fun _ t => RadiusTorsorIsLogRegular Λ t) : MonomialHullChart.ToricChartAssumptions Λ where
  ex := hCh
  base := hToricBaseChange
  good := toricChartIsLogRegular_of_regularOfFlatFormallyEtale Λ hL hE Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat
  mono := toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hE
  face := toricChartFaceIdealIsPrime_of_monomialProperties Λ (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hE)
  gauss := toricChartGaussNormSupermultiplicative_of_hypotheses Λ (flatToricBoundaryHypothesesOfToricChart_of_flat_regular hL hE)
  minExp := hMin
  persist := fun p _ κ _ _ red ee mt sb t ph hW hpu => LogResolutionFromFiniteNormalization.minimalExpansionPersists_of_contractMonomialSpanOfBlowup t (hCM p κ red ee mt sb t ph hW hpu)
  monoExp := fun p _ κ _ _ red ee mt sb t ph hW hpu =>
    LogResolutionFromFiniteNormalization.existsPersistentMinimalExpansion_of_minimalExpansionPersists t (hMin p κ red ee mt sb t ph hW hpu) (LogResolutionFromFiniteNormalization.minimalExpansionPersists_of_contractMonomialSpanOfBlowup t (hCM p κ red ee mt sb t ph hW hpu))
  torsion_good := hTG

end

section

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem equivariantTorsor_of_radiusTorsorIsLogRegular (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hA : OpenMovesHaveSameCenterAndMonomialNorm Λ)
    (hTor : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves Λ p κ red s t φ)
    (hTG : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → RadiusTorsorIsLogRegular Λ t)
    (hC : MonomialChartLogRegularity.BlowupIsLogRegularOnInvariantChart Λ) : RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor Λ :=
  have hBr := MonomialChartLogRegularity.existsInvariantChartOfTorusDescent_of_gradingProperties Λ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
  ReductionsToLocalTilt.equivariantTorusQuotient_of_frobeniusLiftBase Λ hB (finiteNormalization_at_frobeniusLiftBase Λ hB) hA hTor
    (fun p _ κ _ _ red e mt s t φ hW => LogResolutionFromFiniteNormalization.existsRadiusTorsorFrame_of_normalizationFinite (normalizationIsFinite_of_frobeniusLiftBase Λ hW) hW (hTG p κ red e mt s t φ hW))
    (MonomialChartLogRegularity.blowupIsLogRegular_of_blowupIsLogRegularOnInvariantChart Λ hBr hC) (MonomialChartLogRegularity.torusQuotientIsLogRegular_of_blowupIsLogRegularOnInvariantChart Λ hBr hC)

end

section

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem radiusTorsorIsLogRegular_of_chartExists (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hCh : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) : RadiusTorsorIsLogRegular Λ t :=
  LogResolutionFromFiniteNormalization.radiusTorsorIsLogRegular_of_normalizedBlowupProperties hB (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB (finiteNormalization_at_frobeniusLiftBase Λ hB))
    hCh (toricChartIsLogRegular_of_regularOfFlatFormallyEtale Λ hL hE Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat) hToricBaseChange

theorem logRegularOfCube_of_chartExists (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hCh : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) : LogRegularOfCube Λ t :=
  LogResolutionFromFiniteNormalization.logRegularOfCube_of_gradingProperties hB (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB (finiteNormalization_at_frobeniusLiftBase Λ hB))
    hCh (toricChartIsLogRegular_of_regularOfFlatFormallyEtale Λ hL hE Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat) hToricBaseChange

theorem overCube_of_chartExists (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hCh : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) : CubeIsFrameOverBase Λ t :=
  overCube_of_logRegularOfCube Λ hB (logRegularOfCube_of_chartExists Λ hB hL hE hCh hToricBaseChange)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice in
theorem descentInputs_of_contractMonomial (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hCh : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : ForallFrobeniusLiftBase Λ fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t) : MonomialHullChart.ToricChartAssumptions Λ :=
  descentInputs_of_radiusTorsorIsLogRegular Λ hL hE hCh hToricBaseChange
    (fun p _ κ _ _ red ee mt sb t ph hW _ => ChartAxioms.minimalExponentOfChartAxioms Λ p κ red ee mt sb t ph hW (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW)
      hCh (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hE))
    hCM (fun _ _ _ _ _ _ _ _ _ _ _ hW _ => radiusTorsorIsLogRegular_of_chartExists Λ hW hL hE hCh hToricBaseChange)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice in
theorem descent_of_contractMonomial (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hCh : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hCM : ForallFrobeniusLiftBase Λ fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t) :
    TorsorBlowupDescendsToLogBlowup Λ t :=
  DescentOfFiniteNormalization.descent_of_frobeniusLiftBase Λ hB (finiteNormalization_at_frobeniusLiftBase Λ hB) (descentInputs_of_contractMonomial Λ hL hE hCh hToricBaseChange hCM)

theorem chartConditions_of_unramifiedChartStep (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hCrit : ToricChartCriterionOfFG Λ) (hUc : MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ) : MonomialChartLogRegularity.BlowupIsLogRegularOnInvariantChart Λ :=
  MonomialChartLogRegularity.blowupIsLogRegularOnInvariantChart_of_chartAxioms Λ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.monomialIdealIntersectColonPrime Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hB (finiteNormalization_at_frobeniusLiftBase Λ hB)) hCrit
    (toricChartIsNormalOfAway_of_flatCriterion_of_formallyEtale Λ hL hE) (toricChartIsLogRegular_of_regularOfFlatFormallyEtale Λ hL hE Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat) hUc
    (MonomialChartLogRegularity.deltaAtEqTrdegFormula Λ) (MonomialChartLogRegularity.dimensionInequality Λ) (MonomialChartLogRegularity.deltaAtConstantOverParameterLocus Λ) (MonomialChartLogRegularity.deltaSuccOverSimpleTranscendental Λ)

theorem equivariantTorsor_of_chartExists (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hA : OpenMovesHaveSameCenterAndMonomialNorm Λ)
    (hTor : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves Λ p κ red s t φ)
    (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hCh : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCrit : ToricChartCriterionOfFG Λ) (hUc : MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ) : RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor Λ :=
  equivariantTorsor_of_radiusTorsorIsLogRegular Λ hB hA hTor (fun _ _ _ _ _ _ _ _ _ _ _ hW => radiusTorsorIsLogRegular_of_chartExists Λ hW hL hE hCh hToricBaseChange)
    (chartConditions_of_unramifiedChartStep Λ hB hL hE hCrit hUc)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent
