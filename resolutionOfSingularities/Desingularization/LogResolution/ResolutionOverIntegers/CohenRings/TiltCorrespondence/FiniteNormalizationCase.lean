import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.RationalIdealNormInChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.RationalIdealNormOnFrameTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltSupNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceNearTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.IntegralClosureNormBoundOfSeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.HomogeneousClosureOfNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesConditionTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SncPrincipalRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.QuasiProjectiveSectionsDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SpecializationSectionsDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLiftOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealNormGeneratedOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealOfLocalRootsOfMaxNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOpenModel
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveCube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousClosedSubspaceQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecializationCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence

universe u

section
variable (k : Type u) [CommRing k] [IsNoetherianRing k]

theorem idealNormGeneratedOnChart : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormGeneratedOnChart k :=
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k
  have hG := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms k hB
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties k hB hG
  have hC := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms k hB
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealNormGeneratedOnChart k hB hV (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties hB hG hV) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativeCriterion_of_integralClosureProperties k hB hC)
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) hC)

theorem existsIdealOfLocalRootsOfMaxNorm : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm k :=
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k
  have hG := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms k hB
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties k hB hG
  have hC := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms k hB
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsIdealOfLocalRootsOfMaxNorm k hB hV (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties hB hG hV) hC (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativeCriterion_of_integralClosureProperties k hB hC)
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) hC)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ} {F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K jj}

def ofQuasiProjectiveSections (Q : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F := ⟨Q.M, Q.s, Q.ne, Q.hom, Q.aff, Q.cover⟩

def toQuasiProjectiveSections (Q : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F := ⟨Q.M, Q.s, Q.ne, Q.hom, Q.aff, Q.cover⟩

end

section
variable (k : Type u) [CommRing k]

theorem openModelHasQuasiProjectiveSections_of_passesToOpenModel (h : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.OpenModelHasQuasiProjectiveSections k := by
  intro K _ _ _ j F J V' F' hQ a1 a2 a3 a4 a5 a6 a7
  obtain ⟨Q⟩ := hQ
  obtain ⟨Q'⟩ := h K j F J V' F' ⟨ofQuasiProjectiveSections Q⟩ a1 a2 a3 a4 a5 a6 a7
  exact ⟨toQuasiProjectiveSections Q'⟩

theorem cubeHasQuasiProjectiveSections_of_passesToCube (h : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToCube k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CubeHasQuasiProjectiveSections k := by
  intro K _ _ _ j F c₀ K' _ _ _ _ μ F' hQ a1 a2 a3 a4 a5 a6
  obtain ⟨Q⟩ := hQ
  obtain ⟨Q'⟩ := h K j F c₀ K' μ F' ⟨ofQuasiProjectiveSections Q⟩ a1 a2 a3 a4 a5 a6
  exact ⟨toQuasiProjectiveSections Q'⟩

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
include hB

theorem homogeneousClosureOfNormBounds_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousClosureOfNormBounds Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.homogeneousClosureOfNormBounds_of_valuativeCriterion Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureInvariant Λ hB hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hB)

theorem openModelHasQuasiProjectiveSections_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.OpenModelHasQuasiProjectiveSections Λ :=
  openModelHasQuasiProjectiveSections_of_passesToOpenModel Λ <| Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToOpenModel_of_chartAxioms Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN)

theorem reesSpecializationCriterion_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ReesSpecializationCriterion Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.reesSpecializationCriterion_of_modelProperties Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN)

end

section
variable (κ : Type u) [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p] (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p κ)
include hF

theorem reesSpecializationCriterion_residueField : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ReesSpecializationCriterion κ :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.reesSpecializationCriterion_of_modelProperties κ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.idealSheafProperties κ)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.integralClosureProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.normalizedBlowupProperties κ hF) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.modelProperties κ hF)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)

theorem rationalIdealNormTransferInChart_of_monicPolynomialsHaveRoots (hAC : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb]
    [Algebra κ Kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart V Λ K κ Kb hB :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.rationalIdealNormTransferInChart V Λ K κ Kb hB (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)
    (fun n S _ => untiltNormPowEqTiltNorm V n S) (fun n S _ => existsSplitPolynomialApproximatingTilts_of_monicPolynomialsHaveRoots V hAC n S)
    (fun n S _ => existsUniqueTeichmullerLift n S) (fun n S _ => teichmullerLiftIsChartLift V n S) (fun n S _ => correspondenceIffNearTeichmullerLift V n S)
    (existsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB) (existsTiltPointOfChartPoint V Λ K κ Kb)

theorem normFunctionTransfer_of_monicPolynomialsHaveRoots (hAC : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer V Λ κ hB :=
  haveI := hB.noeth
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.normFunctionTransfer_of_rationalIdealNormTransferInChart V Λ κ hB hF1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase Λ p κ red s t φ hB) (existsTiltPointOfTubePoint V κ)
    (idealNormGeneratedOnChart Λ) (idealNormGeneratedOnChart κ) (existsIdealOfLocalRootsOfMaxNorm Λ) (existsIdealOfLocalRootsOfMaxNorm κ)
    (fun K Kb _ _ _ _ => rationalIdealNormTransferInChart_of_monicPolynomialsHaveRoots V Λ κ hB hAC K Kb) (fun K Kb _ _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint V Λ K κ Kb)
    (fun K Kb _ _ _ _ => existsChartLiftOfUntiltPoint V Λ K κ Kb hB) (fun K Kb _ _ _ _ => existsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB)
    (fun K Kb _ _ _ _ => existsTiltPointOfChartPoint V Λ K κ Kb) (fun n S _ => everyPointCorrespondsToTilt V n S)
    (fun n S _ => teichmullerLiftIsChartLift V n S) (fun n S _ => correspondenceIffNearTeichmullerLift V n S) (fun n S _ => existsUniqueTeichmullerLift n S)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.idealSheafProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties κ)

theorem integralClosureInvariantOfNormBound_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IntegralClosureInvariantOfNormBound V Λ κ hB :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.integralClosureInvariantOfNormBound_of_seminormPoint V Λ κ hB (homogeneousClosureOfNormBounds_of_finiteNormalization Λ hB hFN) (supOverOneUnitsGeCoeffUntilt V)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase Λ p κ red s t φ hB)

theorem normDescentAlongLocallyProductMap_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap V Λ κ hB := by
  intro hAC
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.normDescentAlongLocallyProductMap_of_frobeniusLiftBase V Λ κ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureInvariant Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase Λ p κ red s t φ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC) hAC

theorem centerLeIffTiltCenterLe_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hReesConditionIffTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.ReesConditionIffTiltReesCondition V Λ κ hB) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB :=
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase hB
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.centerLeIffTiltCenterLe_of_reesCondition V Λ κ hB (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (reesSpecializationCriterion_of_finiteNormalization Λ hB hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.gradingProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties κ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.normalizedBlowupProperties κ hF)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties κ) (reesSpecializationCriterion_residueField κ hF) hReesConditionIffTilt

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence
