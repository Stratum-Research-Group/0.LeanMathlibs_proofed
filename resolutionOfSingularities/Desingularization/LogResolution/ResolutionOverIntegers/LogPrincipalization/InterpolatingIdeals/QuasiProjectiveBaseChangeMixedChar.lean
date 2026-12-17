import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeOfOpenIsOpenToric
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MapToExtensionFieldSpectrum
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MapIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ProjectiveClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousClosedSubspaceQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace IdealOfSpan
variable {k : Type u} [CommRing k]

theorem piece_eq_top_of_zero {K : Type u} [Field K] [Algebra k K] (G : TorusGrading k K 0) (l : Fin 0 → ℤ) : G.pc l = ⊤ := by
  rw [Subsingleton.elim l 0]
  exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure.piece_zero_eq_top_of_rank_zero G

theorem nonempty_quasiProjectiveSections_of_bijective {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] (hb : Function.Bijective (algebraMap K K')) (F₀ : EquivariantBoundaryVariety k K 0) (F : EquivariantBoundaryVariety k K' 0)
    (hX : F.X = (fun A => mapToExtensionField (K' := K') A) '' F₀.X) (Q : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F₀) : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F) := by
  refine ⟨⟨Q.M, fun i => algebraMap K K' (Q.s i), fun i => ?_, fun i => ⟨0, by rw [piece_eq_top_of_zero]; trivial⟩,
    fun i => ?_, fun R' hR' => ?_⟩⟩
  · exact (map_ne_zero_iff _ (algebraMap K K').injective).2 (Q.ne i)
  · obtain ⟨A, hA, -, hsp⟩ := Q.aff i
    refine ⟨mapToExtensionField (K' := K') A, (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.isNormalAffineChart_mapToExtensionField_iff hb).2 hA, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure.isHomogeneous_subalgebra_of_rank_zero F.G _, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.spec_mapToExtensionField, hsp, hX]
    ext R'
    constructor
    · rintro ⟨R, ⟨hR, hl⟩, rfl⟩
      refine ⟨⟨R, hR, rfl⟩, fun l => ?_⟩
      rw [← map_div₀]
      exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 (hl l)
    · rintro ⟨⟨R, hR, rfl⟩, hl⟩
      refine ⟨R, ⟨hR, fun l => ?_⟩, rfl⟩
      have h := hl l
      rw [← map_div₀] at h
      exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.1 h
  · rw [hX] at hR'
    obtain ⟨R, hR, rfl⟩ := hR'
    obtain ⟨i, hi⟩ := Q.cover R hR
    refine ⟨i, fun l => ?_⟩
    rw [← map_div₀]
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 (hi l)

end IdealOfSpan

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
