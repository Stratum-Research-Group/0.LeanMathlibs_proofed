import Foliation.Curves.GaloisCharts.ZariskiModelOfProperSchemeComplete
import Foliation.Curves.GaloisCharts.ZariskiModelOfSmoothSchemeSmoothPieces

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

namespace Foliation.Curves.GaloisCharts

open GaloisCharts in

theorem exists_isCompleteModel_localRings_eq_stalks_of_isProper : ExistsCompleteModelOfProperScheme.{u} := by
  intro k _ X f _ _
  letI := functionFieldAlgebra f
  let M := modelOnOwnFunctionField f
  have : UniversallyClosed M.s := (inferInstance : UniversallyClosed f)
  refine ⟨_, affineCoverPiecesOfScheme M, ⟨isModelData_affineCoverPiecesOfScheme M, isSeparatedModel_affineCoverPiecesOfScheme M, ?_⟩, ?_, fun h => ⟨isSmoothModel_affineCoverPiecesOfScheme_of_smooth M h, smooth_affineCoverPiecesOfScheme_of_smooth M h⟩⟩
  · intro V hV
    obtain ⟨x, hx⟩ := exists_stalk_dominated_by_valuationSubring_of_universallyClosed M V hV
    exact ⟨M.stalkSubalgebra x, (isLocalRingOfModel_affineCoverPiecesOfScheme_iff M _).2 ⟨x, rfl⟩, hx⟩
  · intro R
    rw [isLocalRingOfModel_affineCoverPiecesOfScheme_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, modelOnOwnFunctionField_pt_coe_eq_stalkImage f x⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, SetLike.coe_injective (hx.trans (modelOnOwnFunctionField_pt_coe_eq_stalkImage f x).symm)⟩

end Foliation.Curves.GaloisCharts
