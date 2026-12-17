import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem essFiniteTypeOfFG : EssFiniteTypeOfFG.{u} := by
  intro kk _ g K _ _ A hA hF
  obtain ⟨s, hs⟩ := hA
  have hle : ∀ y ∈ A, y ∈ Algebra.adjoin g.Eb (s : Set K) := by
    intro y hy
    rw [← hs] at hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap r => exact (Algebra.adjoin g.Eb (s : Set K)).algebraMap_mem (r : g.Eb)
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  rw [Algebra.essFiniteType_iff]
  refine ⟨s, fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
  exact ⟨b, hle b hb, isUnit_iff_ne_zero.2 hb0, by rw [div_mul_cancel₀ _ hb0]; exact hle a ha⟩

end Desingularization.SemistableReduction.LevelIdeals
