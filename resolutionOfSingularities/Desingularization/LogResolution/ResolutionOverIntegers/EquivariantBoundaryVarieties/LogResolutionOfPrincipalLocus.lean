import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem normalizedBlowup_empty {k K : Type u} [CommRing k] [Field K] [Algebra k K] (J : IdealSheaf k K) :
    normalizedBlowup (∅ : PointSpace k K) J = ∅ := by
  ext R'
  simp [normalizedBlowup]

theorem exists_dominated_of_mem_normalizedBlowup {k K : Type u} [CommRing k] [Field K] [Algebra k K] {V : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K}
    (h : R' ∈ normalizedBlowup V J) : ∃ R ∈ V, Dominates R' R ∧ ∃ A : Subalgebra k K, R' ∈ spec A := by
  obtain ⟨R, hR, -, -, -, A, -, hA, hD⟩ := h
  exact ⟨R, hR, hD, A, hA⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupResolution
