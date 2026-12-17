import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousClosedSubspaceQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOpenModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

theorem exists_finset_sum_eq_of_mem_closure {Λ Kt : Type u} [CommRing Λ] [Field Kt] [Algebra Λ Kt] {n : ℕ} (A : Subalgebra Λ Kt)
    (N : Submodule Λ Kt) (pc : (Fin n → ℤ) → Submodule Λ Kt) {a : Kt}
    (ha : a ∈ AddSubmonoid.closure {x | x ∈ A ∧ x ∈ N ∧ ∃ l, x ∈ pc l}) :
    ∃ (L : Finset (Fin n → ℤ)) (al : (Fin n → ℤ) → Kt),
      (∀ l ∈ L, al l ∈ A ∧ al l ∈ pc l ∧ al l ∈ N) ∧ a = ∑ l ∈ L, al l := by
  classical
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨hxA, hxN, l, hl⟩ := hx
    refine ⟨{l}, fun _ => x, ?_, by simp⟩
    intro l' hl'
    rw [Finset.mem_singleton] at hl'
    subst hl'
    exact ⟨hxA, hl, hxN⟩
  | zero => exact ⟨∅, fun _ => 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L1, a1, h1, rfl⟩ := hx
    obtain ⟨L2, a2, h2, rfl⟩ := hy
    refine ⟨L1 ∪ L2, fun l => (if l ∈ L1 then a1 l else 0) + (if l ∈ L2 then a2 l else 0), ?_, ?_⟩
    · intro l _
      have e1 : (if l ∈ L1 then a1 l else 0) ∈ A ∧ (if l ∈ L1 then a1 l else 0) ∈ pc l ∧
          (if l ∈ L1 then a1 l else 0) ∈ N := by
        split_ifs with h
        · exact h1 l h
        · exact ⟨A.zero_mem, (pc l).zero_mem, N.zero_mem⟩
      have e2 : (if l ∈ L2 then a2 l else 0) ∈ A ∧ (if l ∈ L2 then a2 l else 0) ∈ pc l ∧
          (if l ∈ L2 then a2 l else 0) ∈ N := by
        split_ifs with h
        · exact h2 l h
        · exact ⟨A.zero_mem, (pc l).zero_mem, N.zero_mem⟩
      exact ⟨A.add_mem e1.1 e2.1, (pc l).add_mem e1.2.1 e2.2.1, N.add_mem e1.2.2 e2.2.2⟩
    · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
        Finset.union_inter_cancel_right]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum
