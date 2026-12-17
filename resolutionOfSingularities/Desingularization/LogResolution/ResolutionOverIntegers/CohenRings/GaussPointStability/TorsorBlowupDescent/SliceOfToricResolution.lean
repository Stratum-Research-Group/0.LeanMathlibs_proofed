import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.UniformSlices
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SliceCubeGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.PrincipalPullbackGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.MonomialGeneratorOnCube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SideLeafGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.EquivariantCubeLeaf
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SideLeafBoundOfCubeDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorsorMonomialBlowupOfCube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.LogRegularRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.LevelIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubfieldRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.EquivariantLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.UnitLocusInTorsorBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

theorem sliceForAllBases_of_existsSideLeafOverWallForAllBases (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hN2 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus k)
    (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) (hGrad : GradingProperties k) (hLG : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalOfNormalizedBlowup k t)
    (hRadiusTorsorFrame : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t) (hLC : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsNormalizedBlowupCompEq k t)
    (hMX : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k t) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k t) (hCG : ExtensionByClosure k)
    (hLogBlowupTransOfGood : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase k t) (hMI : MonomialIdealInvariant k) (htg : ForallFrobeniusLiftBase k fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular k t)
    (hD2I : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsCoherent k) (hD2C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k) (hDI : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.TorusQuotientCoveredByHomogeneousCharts k)
    (hEQ : MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k t) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hLogBlowupOpen : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice.LogBlowupOpenInModel k) (hU : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice.UnitLocusIsHomogeneousOpen k)
    (hMonomialBoundOnBlowupOfPrincipal : MonomialHullDescent.MonomialBoundOnBlowupOfPrincipal k t) (hBB : MonomialHullDescent.MonomialBoundDescendsFromBlowup k t) (hCL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.ExistsCubeLiftWithNorm k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable k)
    (hKr : KrullDomainProperty k) (hNF : NormalizationFinite k)
    (hD3 : TorsorBlowupDescendsToLogBlowup k) (hLA : ExistsEquivariantLeafForAllBases k p κ red s t φ) (hSideLeafAllBases : ExistsSideLeafOverWallForAllBases k p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermSlices k p κ red s t φ := by
  have hCD : CubeLogBlowupDescends k := cubeLogBlowupDescends_of_exists_torsorMonomialBlowup k hD3 hRadiusTorsorFrame hLC (fun p _ κ _ _ red ee mt sb t ph hW0 hpu => by
    have := hW0.charZero
    exact existsTorsorMonomialBlowupOfCube_of_monomialBlowupsExtend k t hb hv hI hN hN2 hm (hLG p κ red ee mt sb t ph hW0 hpu)
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.unitLocusSubsetBlowupOfTorsorBlowup_of_chartAxioms k hb hv hI hN hN2 hm hGrad hKr hNF)
      (TorsorMonomialExtension.monomialBlowupsExtendOnTorsor_of_logRegular hb hv hI hN hm hCG (hMX p κ red ee mt sb t ph hW0 hpu) (hLogBlowupTransOfGood p κ red ee mt sb t ph hW0 hpu)
        (hLG p κ red ee mt sb t ph hW0 hpu) hMI (htg p κ red ee mt sb t ph hW0 hpu)))
  intro hW0
  have hpu : ¬ IsUnit (p : k) := hW0.p_mem_maximalIdeal
  refine sliceForAllBases_of_cubeLift k p κ red s t φ hFN hCL ?_ hE (hMX p κ red e m s t φ hW0 hpu) hGO hW0
  intro hBR K _ _ _ O _ _ _ V B T hG hGV hOK
  refine ⟨?_, ?_, ?_⟩
  · exact sliceCubeGeometry_of_existsSideLeafOverWallForAllBases k p κ red s t φ hb hv hp hm hNV hD2I hD2C hEQ hL hLogBlowupOpen hU
      (existsEquivariantCubeLeafOverWallForAllBases_of_leaf k p κ red s t φ hb hv hI hp hNV hLA)
      hSideLeafAllBases (sideLeafMonomiallyBoundedForAllBases_of_cubeLogBlowupDescends k p κ red s t φ hb hv hp hCD hMonomialBoundOnBlowupOfPrincipal hBB) hBR K O V B T hG hGV hOK
  · exact weightBlowupDescendsOnCube_forAllBases_of_chartAxioms k p κ red s t φ hb hv hU hL hD2C hDI hBR K O V B T hG hGV hOK
  · exact existsMonomialGeneratorOfPrincipalOnCube_forAllBases k p κ red s t φ hb hv hp hm hNV hD2I hD2C
      (torusDescentHypothesesOnUnitLocusForAllBases_of_chartAxioms k p κ red s t φ hb hv hU hL) hBR K O V B T hG hGV hOK

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
