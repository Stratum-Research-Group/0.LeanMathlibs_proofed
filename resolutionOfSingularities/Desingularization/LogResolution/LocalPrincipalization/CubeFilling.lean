import Desingularization.CubePatching.PointwiseModelSystem
import Desingularization.CubePatching.ClosedUnderOperations
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.CubePatching.SeenByAllFunctions
namespace Desingularization.Patching.PointwiseModelSystem
open Set
namespace CubeCombinatorics

theorem exists_linearIndependent_comp_of_mem_span {ι : Type*} (v : ι → ℝ) {m} {u : Fin m → ℝ} (hu : LinearIndependent ℚ u)
    (h : ∀ j, u j ∈ Submodule.span ℚ (range v)) : ∃ e : Fin m → ι, LinearIndependent ℚ fun j => v (e j) := by
  classical
  obtain ⟨κ, a, -, hs, hli⟩ := exists_linearIndependent' ℚ v
  obtain ⟨e⟩ : Nonempty (Fin m ↪ κ) := by
    rcases finite_or_infinite κ with hκ | hκ
    · let := Fintype.ofFinite κ
      apply Function.Embedding.nonempty_of_card_le
      refine (linearIndependent_le_span_aux' u hu (range (v ∘ a)) ?_).trans (Fintype.card_range_le _)
      rintro _ ⟨j, rfl⟩
      rw [hs]
      exact h j
    · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding κ)⟩
  exact ⟨fun j => a (e j), hli.comp e e.injective⟩

end CubeCombinatorics
end Desingularization.Patching.PointwiseModelSystem
