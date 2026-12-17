import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem pullback_space_eq {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J) {R : Subalgebra k K}
    (hR : R ∈ F.X) : pullback F.X J R = J R := by
  have hset : {f | ∃ R' ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R' ∧ f ∈ J R'} = J R := by
    ext f
    constructor
    · rintro ⟨R', hR', hd, hf⟩
      obtain ⟨O, hO, hdO⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates (LiftedSeminorms.isLocalSubalgebra_of_mem F.var hR)
      have e : R' = R := F.var.2 R' hR' R hR O hO (NormalAffineChart.dominates_trans hdO hd) hdO
      rw [← e]
      exact hf
    · intro hf
      exact ⟨R, hR, NormalAffineChart.dominates_refl _, hf⟩
  obtain ⟨S, -, e⟩ := LogCoordinates.exists_subset_eq_spanIn_of_isCoherentIdeal F.var hJ hR
  unfold pullback
  rw [hset, e]
  unfold spanIn
  rw [Submodule.span_eq]

theorem isStrictNormalCrossingsPrincipal_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (hs : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal π' R := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt at *
  rw [← h]
  exact hs

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure
