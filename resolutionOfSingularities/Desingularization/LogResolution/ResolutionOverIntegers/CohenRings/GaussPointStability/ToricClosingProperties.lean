import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GluingForAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BaseGermGluing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivarianceOfGeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularLogBlowupPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MixedCharacteristicHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceOfMinimalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAssumptions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.DescentOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrobeniusLiftBaseDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealProductGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousChartQuotientKrull
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LogBlowupOpenInModel
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogBlowupPointLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingPropertiesOfToricCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartFaceIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.GaussNormSupermultiplicativity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem frobeniusLiftBase_finiteNormalization (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB

theorem not_isUnit_natCast_of_frobeniusLiftBase (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ¬ IsUnit ((p : ℕ) : Λ) := by
  intro hu
  have h1 : ((p : ℕ) : Λ) ∈ IsLocalRing.maximalIdeal Λ := by
    rw [← hB.red_ker, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero κ p
  exact (IsLocalRing.mem_maximalIdeal _).1 h1 hu

theorem toricClosingProperties_of_forallFrobeniusLiftBase (hTall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ForallFrobeniusLiftBase Λ fun _ t => ToricClosingProperties Λ t)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ToricClosingProperties Λ t :=
  hTall p κ red e m s t φ hB (not_isUnit_natCast_of_frobeniusLiftBase hB)

theorem monomialIdealExtendsFromOpen_of_toricClosingProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hT : ToricClosingProperties Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.MonomialIdealExtendsFromOpen Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.extension_of_frobeniusLiftBase hB (frobeniusLiftBase_finiteNormalization hB) hT.exists_monomial_admissibleIdeal hT.logComp hT.isLogRegularPrincipal_normalizedBlowup

theorem existsSncBlowupsCentringDominatedPoints_of_toricClosingProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hT : ToricClosingProperties Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.existsSncBlowupsCentringDominatedPoints_of_frobeniusLiftBase hB (frobeniusLiftBase_finiteNormalization hB) hT.exists_monomial_admissibleIdeal hT.logComp hT.isLogRegularPrincipal_normalizedBlowup hT.exists_snc_logResolution
    hT.existsMinimalMonomialExpansion hT.minimalExpansionPersists

theorem isLogRegularOfLogBlowupPoint_of_toricChartIsLogRegular (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hExistsToricChartOfPrincipal : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hTG : ToricChartIsLogRegular Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms.isLogRegular_logBlowupPoint_of_goodChart Λ p κ red e m s t φ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) hExistsToricChartOfPrincipal hTG hToricBaseChange

end

section
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem logRegularLocusEquivariant_of_logRegularLocusHomogeneous (hGI : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => LogRegularLocusHomogeneous k t) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.LogRegularLocusEquivariant k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt sb t φ hBW hAC hCy F₀ N l X' hBo _ s hs
  have hFN := frobeniusLiftBase_finiteNormalization hBW
  have hBase := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBW
  have hW : X'.F.IsBlowupModel (normalizedBlowup X'.F.X s) := ⟨s, hs.1, rfl⟩
  have hinv := hGI p κ red e mt sb t φ hBW (not_isUnit_natCast_of_frobeniusLiftBase hBW) K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hBase F₀.algebraMap_mem_boundaryIdeal X') _ hW
    (fun R hR _ => Or.inl (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts.pullback_boundaryIdeal_principal_monomial_of_isModel hBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hBW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBW)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hBW hFN) F₀.pinv X' hW hR).1)
  refine ⟨hinv, fun R hR => hR.2, fun P hP Q hQ => ?_⟩
  have hPX : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.untiltTube_normalizedBlowup_subset (V := V) X'.F X'.F.X s
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.UntiltTubeInclusion.untiltTube_subset_untiltTube (by intro R hR; exact hR.1) hP)
  obtain ⟨-, -, ⟨R, hR, hc⟩, -⟩ := hP
  obtain ⟨h1, h2⟩ := hA K K' p O V κ red e mt sb t φ hBW hAC hCy F₀ (some N) l X' hBo X'.F.X s (Or.inl rfl) hs.1 P R
    hPX hR.1 hc (fun Q' hQ' => hs.2.2.2.2 P hPX Q' hQ') Q hQ
  exact ⟨R, hR, h1, h2⟩

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem normSphereGermGlues_of_toricClosingProperties (hT : ToricClosingProperties Λ t) (hLogRegBlowupPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormSphereGermGlues Λ p κ red s t φ := by
  intro hB
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.normSphereGermGlues_of_toricClosingProperties Λ p κ red s t φ (frobeniusLiftBase_finiteNormalization hB) hT hLogRegBlowupPoint hB

theorem geometricInputs_of_toricClosingProperties {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hT : ToricClosingProperties Λ t) (hGL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.LogRegularLocusEquivariant Λ)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.GeometricInputs Λ t :=
  have hFN := frobeniusLiftBase_finiteNormalization hB
  { base := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
    var := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
    idls := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
    normalizedBlowupProperties := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN
    nbl2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hB hFN
    valuation_point := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
    goodPOpen := hT.goodPOpen
    model := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
    mon3 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialHullIsCoherentMonomial Λ hB hFN
    pullbackIdealQuasiCoherent := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.pullbackIsQIdeal Λ hB hFN
    toric := hT.exists_monomial_admissibleIdeal
    logres := hT.exists_snc_logResolution
    isPrincipalAt_of_isSeenMonomially := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups.monomialBoundOnBlowupOfPrincipal_of_logRegularPrincipal Λ t (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) hT.isLogRegularPrincipal_normalizedBlowup
    blowup_logRegular_ball := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularBlowupDescent.monomialBoundDescendsFromLogRegularBlowup_of_persists Λ t (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.pullbackIsQIdeal Λ hB hFN) hT.existsMinimalMonomialExpansion hT.minimalExpansionPersists
    existsSncBlowupsDominatedPts := existsSncBlowupsCentringDominatedPoints_of_toricClosingProperties hB hT
    goodLoc := hGL
    logBlowup_equivariant := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.logBlowupEquiv_of_comparisonLemma Λ hL
    ext := hE }

theorem baseGermGlues_of_toricClosingProperties (hT : ToricClosingProperties Λ t) (hLogRegBlowupPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint Λ t)
    (hGL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.LogRegularLocusEquivariant Λ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermGlues Λ p κ red s t φ := by
  intro hB
  have hFN := frobeniusLiftBase_finiteNormalization hB
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ReductionsToLocalTilt.baseGermGlues_of_equivariance_of_locallyEquivalent Λ p κ red s t φ
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.equivarianceForAllFaithfulBases_of_geometricInputs Λ p κ red s t φ (geometricInputs_of_toricClosingProperties hB hT hGL hL hE))
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularLocalStatement.localStatementForAllBases_of_isLogRegularOfLogBlowupPoint Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB)
      hLogRegBlowupPoint hT.goodOpen) hB

theorem baseGermSlices_of_logRegularLocusEquivariant (hTall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ForallFrobeniusLiftBase Λ fun _ t => ToricClosingProperties Λ t)
    (hToricChart : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart.ToricChartAssumptions Λ) (hTP : ToricPrincipalizationOfGoodOverBase Λ t) (hD2C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.CubeWeightIdealBlowupDescends Λ)
    (hGL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.LogRegularLocusEquivariant Λ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermSlices Λ p κ red s t φ := by
  intro hB
  have hFN := frobeniusLiftBase_finiteNormalization hB
  have hT : ToricClosingProperties Λ t := toricClosingProperties_of_forallFrobeniusLiftBase hTall hB
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  have hv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN
  have hN2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hB hFN
  have hNV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hB hFN
  have hG := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB
  have hKr := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN
  have hDI : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.TorusQuotientCoveredByHomogeneousCharts Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousChartCover.torusQuotientCoveredByHomogeneousCharts_of_gradingProperties Λ hb hG hI hv hNV
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousChartQuotient.quotientOfHomogeneousChartIsHomogeneousChart_of_krullDomainProperty Λ hb hG hKr hNF)
  have hBB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.MonomialBoundDescendsFromBlowup Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.logBlowupDescent_of_hullDomination Λ t hv hN hp
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialHullIsCoherentMonomial Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.pullbackIsQIdeal Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.monomialHullContainedInDominatingSpan_of_persists Λ t hv hN hT.existsMinimalMonomialExpansion hT.minimalExpansionPersists)
  have hIP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WeightIdealMonomialOnTorsorBlowup Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WeightIdealMonomiality.weightIdealMonomialOnTorsorBlowup_of_localToricForm Λ hv hI hN
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LocalToricForm.torsorBlowupHasLocalToricForm_of_toricChart Λ hN hToricChart.ex hToricChart.base hToricChart.good hToricChart.mono) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LocalToricForm.monomialEqUnitMulHomogeneous_of_minimalExpansion Λ hN hToricChart.minExp hToricChart.persist)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SliceFromGeometricInputs.sliceForAllBases_of_monomialPointHypothesis Λ p κ red s t φ hFN hb hv hp hm hI hN hN2 hNV hG
    (fun p _ κ _ _ red ee mt sb t ph hW hpu => (hTall p κ red ee mt sb t ph hW hpu).isLogRegularPrincipal_normalizedBlowup)
    (fun p _ κ _ _ red ee mt sb t ph hW hpu => (hTall p κ red ee mt sb t ph hW hpu).radiusTorsorI)
    (fun p _ κ _ _ red ee mt sb t ph hW hpu => (hTall p κ red ee mt sb t ph hW hpu).logComp)
    (fun p _ κ _ _ red ee mt sb t ph hW hpu => (hTall p κ red ee mt sb t ph hW hpu).existsPersistentMinimalExpansion)
    hT.goodOpen (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.extensionByClosure Λ hB)
    (fun p _ κ _ _ red ee mt sb t ph hW hpu => (hTall p κ red ee mt sb t ph hW hpu).isLogBlowupTransOfGoodOverBase)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialIdealInvariant Λ hB)
    (fun p _ κ _ _ red ee mt sb t ph hW hpu => (hTall p κ red ee mt sb t ph hW hpu).radiusTorsorOfIdeals_isLogRegular)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.weightIdealProductIsCoherent_of_gradingProperties Λ hb hG hI) hD2C hDI (existsSncBlowupsCentringDominatedPoints_of_toricClosingProperties hB hT) hL
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus.logBlowupOpenInModel_of_normalizedBlowupProperties Λ hm hN) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus.unitLocusIsHomogeneousOpen_of_modelProperties Λ hb hG hv hm)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups.monomialBoundOnBlowupOfPrincipal_of_logRegularPrincipal Λ t hv hI hN hp hm hT.isLogRegularPrincipal_normalizedBlowup) hBB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SliceCubeLifts.existsCubeLiftWithNorm_of_frobeniusLiftBase Λ hB hFN) hE
    hKr hNF (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureInvariant Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.iteratedBlowupIsBlowup_of_frobeniusLiftBase Λ hB hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.eqIntegralClosureOfEqIdealNorm Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.baseDescent_of_frobeniusLiftBase Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.DescentOfFiniteNormalization.torsorLift_of_frobeniusLiftBase Λ hB hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart.monomialNormDescendsFromSliceTorsor_of_finiteNormalization Λ hFN hToricChart) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen Λ hB hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionIsVariety Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionDominatesUnique Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionGradingExists Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionBlowupComm Λ hB hFN) hT.isLogRegular_cube hTP (geometricInputs_of_toricClosingProperties hB hT hGL hL hE) hIP hB

theorem baseGermSlices_of_openMovesSameCenterMonomialNorm (hTall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ForallFrobeniusLiftBase Λ fun _ t => ToricClosingProperties Λ t)
    (hToricChart : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart.ToricChartAssumptions Λ) (hTP : ToricPrincipalizationOfGoodOverBase Λ t) (hD2C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.CubeWeightIdealBlowupDescends Λ)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermSlices Λ p κ red s t φ :=
  baseGermSlices_of_logRegularLocusEquivariant Λ p κ red s t φ hTall hToricChart hTP hD2C
    (logRegularLocusEquivariant_of_logRegularLocusHomogeneous Λ (fun p _ κ _ _ red ee mt sb t ph hW hpu => (hTall p κ red ee mt sb t ph hW hpu).goodInv) hA) hL hE

end

section
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem toricClosingProperties_of_contractMonomialSpanOfBlowup (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) :
    ToricClosingProperties Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricClosingProperties_of_contractMonomialSpan hB hE hToricBaseChange hCM hL hFE

theorem forallFrobeniusLiftBase_toricClosingProperties (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCMall : ForallFrobeniusLiftBase Λ fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t) (hL : FlatOfFlatModRegularElement.{u})
    (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ForallFrobeniusLiftBase Λ fun _ t => ToricClosingProperties Λ t :=
  fun p _ κ _ _ red ee mt sb t ph hW hpu =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricClosingProperties_of_contractMonomialSpan hW hE hToricBaseChange (hCMall p κ red ee mt sb t ph hW hpu) hL hFE

theorem isLogRegularOfLogBlowupPoint_of_existsToricChartOfPrincipal (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.IsLogRegularOfLogBlowupPoint Λ t :=
  isLogRegularOfLogBlowupPoint_of_toricChartIsLogRegular hB hE hToricBaseChange (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartIsLogRegular_of_flatOfFlatModRegularElement (Λ := Λ) hL hFE)

theorem toricChartAssumptions_of_existsToricChartOfPrincipal (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCMall : ForallFrobeniusLiftBase Λ fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t) (hL : FlatOfFlatModRegularElement.{u})
    (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart.ToricChartAssumptions Λ where
  ex := hE
  base := hToricBaseChange
  good := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricChartIsLogRegular_of_flatOfFlatModRegularElement (Λ := Λ) hL hFE
  mono := toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hFE
  face := toricChartFaceIdealIsPrime_of_monomialProperties Λ (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hFE)
  gauss := toricChartGaussNormSupermultiplicative_of_hypotheses Λ (flatToricBoundaryHypothesesOfToricChart_of_flat_regular hL hFE)
  minExp := fun p _ κ _ _ red ee mt sb t ph hW hpu => (forallFrobeniusLiftBase_toricClosingProperties hE hToricBaseChange hCMall hL hFE p κ red ee mt sb t ph hW hpu).existsMinimalMonomialExpansion
  persist := fun p _ κ _ _ red ee mt sb t ph hW hpu => (forallFrobeniusLiftBase_toricClosingProperties hE hToricBaseChange hCMall hL hFE p κ red ee mt sb t ph hW hpu).minimalExpansionPersists
  monoExp := fun p _ κ _ _ red ee mt sb t ph hW hpu => (forallFrobeniusLiftBase_toricClosingProperties hE hToricBaseChange hCMall hL hFE p κ red ee mt sb t ph hW hpu).existsPersistentMinimalExpansion
  torsion_good := fun p _ κ _ _ red ee mt sb t ph hW hpu => (forallFrobeniusLiftBase_toricClosingProperties hE hToricBaseChange hCMall hL hFE p κ red ee mt sb t ph hW hpu).radiusTorsorOfIdeals_isLogRegular

theorem monomialIdealExtendsFromOpen_of_contractMonomialSpanOfBlowup (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.MonomialIdealExtendsFromOpen Λ t :=
  monomialIdealExtendsFromOpen_of_toricClosingProperties hB (toricClosingProperties_of_contractMonomialSpanOfBlowup hB hE hToricBaseChange hCM hL hFE)

theorem existsSncBlowupsCentringDominatedPoints_of_contractMonomialSpanOfBlowup (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ t :=
  existsSncBlowupsCentringDominatedPoints_of_toricClosingProperties hB (toricClosingProperties_of_contractMonomialSpanOfBlowup hB hE hToricBaseChange hCM hL hFE)

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem logRegularLocusEquivariant_of_existsToricChartOfPrincipal (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hL : FlatOfFlatModRegularElement.{u})
    (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.LogRegularLocusEquivariant Λ :=
  logRegularLocusEquivariant_of_logRegularLocusHomogeneous Λ (fun _ _ _ _ _ _ _ _ _ _ _ hW _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.logRegularLocusHomogeneous_of_existsToricChartOfPrincipal hW hE hToricBaseChange hL hFE) hA

theorem normSphereGermGlues_of_contractMonomialSpanOfBlowup (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormSphereGermGlues Λ p κ red s t φ := by
  intro hB
  exact normSphereGermGlues_of_toricClosingProperties Λ p κ red s t φ (toricClosingProperties_of_contractMonomialSpanOfBlowup hB hE hToricBaseChange hCM hL hFE) (isLogRegularOfLogBlowupPoint_of_existsToricChartOfPrincipal hB hE hToricBaseChange hL hFE) hB

theorem baseGermGlues_of_contractMonomialSpanOfBlowup (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hL2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermGlues Λ p κ red s t φ := by
  intro hB
  exact baseGermGlues_of_toricClosingProperties Λ p κ red s t φ (toricClosingProperties_of_contractMonomialSpanOfBlowup hB hE hToricBaseChange hCM hL hFE) (isLogRegularOfLogBlowupPoint_of_existsToricChartOfPrincipal hB hE hToricBaseChange hL hFE)
    (logRegularLocusEquivariant_of_existsToricChartOfPrincipal Λ hE hToricBaseChange hL hFE hA) hL2 hX hB

theorem baseGermSlices_of_contractMonomialSpanOfBlowup (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCMall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ForallFrobeniusLiftBase Λ fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ContractMonomialSpanOfBlowup Λ t)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hTor : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e mt : ℕ) (s : Fin e → Λ)
      (t : Fin mt → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves Λ p κ red s t φ)
    (hUG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupIsLogRegular Λ) (hDG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientIsLogRegular Λ)
    (hL2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable Λ) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesHaveSameCenterAndMonomialNorm Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermSlices Λ p κ red s t φ := by
  intro hB
  exact baseGermSlices_of_openMovesSameCenterMonomialNorm Λ p κ red s t φ (forallFrobeniusLiftBase_toricClosingProperties hE hToricBaseChange hCMall hL hFE) (toricChartAssumptions_of_existsToricChartOfPrincipal hE hToricBaseChange hCMall hL hFE)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread.toricPrincipalizationOfGoodOverBase_of_contractMonomialSpan hB hE hToricBaseChange (hCMall p κ red e m s t φ hB (not_isUnit_natCast_of_frobeniusLiftBase hB)) hL hFE)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.cubeWeightIdealBlowupDescends_of_moveCondition Λ hB (frobeniusLiftBase_finiteNormalization hB) hA hTor hUG hDG) hL2 hX hA hB

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent
