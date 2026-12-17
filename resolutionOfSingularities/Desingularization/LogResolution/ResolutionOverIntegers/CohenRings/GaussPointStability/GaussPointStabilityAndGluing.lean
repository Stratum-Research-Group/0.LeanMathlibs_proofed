import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussNormHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMovesMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularityReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatPAdicLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClosingPropertiesOfBaseChangeRelations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem contractMonomialSpanOfBlowup_of_forallFrobeniusLiftBase (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (hCM : EquivariantSlice.ForallFrobeniusLiftBase Λ fun _ t => LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t) : LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t :=
  hCM p κ red e m s t φ hB (not_isUnit_natCast_of_frobeniusLiftBase hB)

theorem blowupIsLogRegular_and_torusQuotientIsLogRegular (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hCr : ToricChartCriterionOfFG Λ) (hUc : MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ) : BlowupIsLogRegular Λ ∧ TorusQuotientIsLogRegular Λ :=
  have hBr := MonomialChartLogRegularity.existsInvariantChartOfTorusDescent_of_gradingProperties Λ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
  have hC := chartConditions_of_unramifiedChartStep Λ hB hL hFE hCr hUc
  ⟨MonomialChartLogRegularity.blowupIsLogRegular_of_blowupIsLogRegularOnInvariantChart Λ hBr hC, MonomialChartLogRegularity.torusQuotientIsLogRegular_of_blowupIsLogRegularOnInvariantChart Λ hBr hC⟩

theorem gaussPointAndStabilityProperties_of_contractMonomialSpan (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hLocalTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.LocalTiltExists Λ)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hExistsToricChart : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : EquivariantSlice.ForallFrobeniusLiftBase Λ fun _ t => LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t)
    (hTor : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves Λ p κ red s t φ)
    (hCr : ToricChartCriterionOfFG Λ) (hUc : MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GaussPointAndStabilityProperties Λ t :=
  have hA := moveCondition_of_frobeniusLiftBase Λ hB hLocalTilt
  ⟨gaussPointExistsUnique_of_localTiltExists Λ hB hLocalTilt hL hFE, gaussPointIsHomogeneousValuation_of_localTiltExists Λ hB hLocalTilt hL hFE, gaussPointPreservesMonomialNorms_of_localTiltExists Λ hB hLocalTilt hL hFE, existsStableIdealOfSupIdealNorm_of_localTiltExists Λ hB hLocalTilt hL hFE,
    isPrincipalAtCenterOfStableIdeal_of_localTiltExists Λ hB hLocalTilt hL hFE, isEquivariantOfStableOnBlowup_of_localTiltExists Λ hB hLocalTilt, pulledIdealContainingBoundaryPowerStable_of_frobeniusLiftBase Λ hB, descent_of_contractMonomial Λ hB hL hFE hExistsToricChart hToricBaseChange hCM,
    equivariantOpenExtendsToStable_of_localTiltExists Λ hB hLocalTilt hL hFE, hA, equivariantTorsor_of_chartExists Λ hB hA hTor hL hFE hExistsToricChart hToricBaseChange hCr hUc,
    gammaResolution_of_flatEtaleCriteria Λ hB hLocalTilt hL hFE⟩

theorem gaussPointStabilityAndGluingProperties_of_contractMonomialSpan (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hLocalTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.LocalTiltExists Λ)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hExistsToricChart : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : EquivariantSlice.ForallFrobeniusLiftBase Λ fun _ t => LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t)
    (hTor : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves Λ p κ red s t φ)
    (hCr : ToricChartCriterionOfFG Λ) (hUc : MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GaussPointStabilityAndGluingProperties Λ p κ red s t φ :=
  have hA := moveCondition_of_frobeniusLiftBase Λ hB hLocalTilt
  have hL2 := equivariantClosedUnderOpenAndMonomialBlowupOverBase_of_localTiltExists Λ hB hLocalTilt hExistsToricChart hToricBaseChange hL hFE
  have hX := equivariantOpenExtendsToStable_of_localTiltExists Λ hB hLocalTilt hL hFE
  have hCMd := contractMonomialSpanOfBlowup_of_forallFrobeniusLiftBase Λ p κ red s t φ hB hCM
  have hG := blowupIsLogRegular_and_torusQuotientIsLogRegular Λ p κ red s t φ hB hL hFE hCr hUc
  ⟨gaussPointAndStabilityProperties_of_contractMonomialSpan Λ p κ red s t φ hB hLocalTilt hL hFE hExistsToricChart hToricBaseChange hCM hTor hCr hUc, monomialIdealExtendsFromOpen_of_contractMonomialSpanOfBlowup hB hExistsToricChart hToricBaseChange hCMd hL hFE,
    existsSncBlowupsCentringDominatedPoints_of_contractMonomialSpanOfBlowup hB hExistsToricChart hToricBaseChange hCMd hL hFE, overCube_of_chartExists Λ hB hL hFE hExistsToricChart hToricBaseChange, hL2,
    normSphereGermGlues_of_contractMonomialSpanOfBlowup Λ p κ red s t φ hExistsToricChart hToricBaseChange hCMd hL hFE, baseGermGlues_of_contractMonomialSpanOfBlowup Λ p κ red s t φ hExistsToricChart hToricBaseChange hCMd hL hFE hL2 hX hA,
    baseGermSlices_of_contractMonomialSpanOfBlowup Λ p κ red s t φ hExistsToricChart hToricBaseChange hCM hL hFE hTor hG.1 hG.2 hL2 hX hA⟩

theorem forallFrobeniusLiftBase_contractMonomialSpanOfBlowup (hExistsToricChart : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hBC : ToricChartBaseChangeRelations Λ) (hL : FlatOfFlatModRegularElement.{u})
    (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : EquivariantSlice.ForallFrobeniusLiftBase Λ fun _ t => LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t :=
  fun _ _ _ _ _ _ _ _ _ _ _ hW _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.contractMonomialSpanOfBlowup_of_baseChangeRelations hW hExistsToricChart hToricBaseChange hBC hL hFE

theorem gaussPointStabilityAndGluingProperties_of_baseChangeRelations (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hLocalTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.LocalTiltExists Λ)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hExistsToricChart : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hBC : ToricChartBaseChangeRelations Λ)
    (hTor : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves Λ p κ red s t φ)
    (hCr : ToricChartCriterionOfFG Λ) (hUc : MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GaussPointStabilityAndGluingProperties Λ p κ red s t φ :=
  gaussPointStabilityAndGluingProperties_of_contractMonomialSpan Λ p κ red s t φ hB hLocalTilt hL hFE hExistsToricChart hToricBaseChange (forallFrobeniusLiftBase_contractMonomialSpanOfBlowup Λ hExistsToricChart hToricBaseChange hBC hL hFE) hTor hCr hUc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent
