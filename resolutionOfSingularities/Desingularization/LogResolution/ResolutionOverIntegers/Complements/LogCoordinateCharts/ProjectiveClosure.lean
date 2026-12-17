import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ProjectiveChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOpenModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
universe u

variable {Λ : Type u} [CommRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY]

theorem piece_zero_eq_top_of_rank_zero (G : TorusGrading Λ KY 0) : G.pc 0 = ⊤ := by
  have hsup : (⨆ l, G.pc l) = G.pc 0 := by
    apply le_antisymm
    · exact iSup_le fun l => le_of_eq (congrArg G.pc (Subsingleton.elim l 0))
    · exact le_iSup G.pc 0
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have hi := G.inv 0 b hb
  have hm := G.mul 0 (-0) a b⁻¹ ha hi
  simp only [neg_zero, add_zero] at hm
  rwa [div_eq_mul_inv]

theorem isHomogeneous_of_rank_zero (G : TorusGrading Λ KY 0) (x : KY) : IsHomogeneous G x := ⟨0, by rw [piece_zero_eq_top_of_rank_zero G]; trivial⟩

theorem isHomogeneous_subalgebra_of_rank_zero (G : TorusGrading Λ KY 0) (A : Subalgebra Λ KY) : G.IsHomogeneous A := by
  intro x hx
  exact Submodule.mem_iSup_of_mem 0 ⟨by rw [piece_zero_eq_top_of_rank_zero G]; trivial, hx⟩

theorem le_of_mem_spec {A R : Subalgebra Λ KY} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ProjectiveClosure
