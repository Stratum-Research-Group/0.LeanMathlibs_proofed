import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeTowerExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceDescentOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GermSlice
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

theorem cubeTower_isCubeOf : LevelUnitLocus.TowerStepIsCubeFrame k p κ red s t φ := fun _ _ _ _ _ _ T i => T.isCubeOf i

theorem sliceForAllBases_of_uniformSlices (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) (HU : LevelUnitLocus.SliceDescentOpenForAllFaithfulBases k p κ red s t φ)
    (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable k) (hMX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k t) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermSlices k p κ red s t φ := by
  intro hW K _ _ _ O _ _ _ V B T h hV hB
  have hSeenMonomiallyTransfers := CubeTowerExtension.isSeenMonomiallyTransfers_of_logRegularLocusOpen hW hFN hMX hGO
  have hExt := CubeTowerExtension.extendsToStableIdeal_of_isSeenMonomiallyTransfers hW hE hSeenMonomiallyTransfers V B T hV hB
  exact germ_slice_of_germPointwiseSlice h (germPointwiseSlice_of_extension h (HU hW K O V B T h hV hB) hExt)

theorem sliceForAllBases_of_cubeLift (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) (hCL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.ExistsCubeLiftWithNorm k)
    (H : LevelUnitLocus.SliceCubeGeometryForAllBases k p κ red s t φ) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable k) (hMX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k t)
    (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermSlices k p κ red s t φ := by
  have HU := LevelUnitLocus.sliceDescentOpenForAllFaithfulBases_of_sliceCubeGeometry k p κ red s t φ hCL (cubeTower_isCubeOf k p κ red s t φ) H
  exact sliceForAllBases_of_uniformSlices k p κ red s t φ hFN HU hE hMX hGO

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
