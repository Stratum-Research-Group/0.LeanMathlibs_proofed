import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
open MvPolynomial
theorem exists_mvPolynomial_aeval_eq_of_mem_closure {Eb K : Type*} [Field Eb] [Field K] [Algebra Eb K]
    (E : Subfield Eb) {n : ℕ} (x : Fin n → K) {y : K}
    (hy : y ∈ Subring.closure (algebraMap Eb K '' (E : Set Eb) ∪ Set.range x)) :
    ∃ P : MvPolynomial (Fin n) E, aeval x (map (algebraMap E Eb) P) = y := by
  induction hy using Subring.closure_induction with
  | mem z hz =>
    rcases hz with ⟨c, hc, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨C ⟨c, hc⟩, by simp only [map_C, aeval_C]; rfl⟩
    · exact ⟨X i, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P + Q, by simp⟩
  | neg a _ ha =>
    obtain ⟨P, rfl⟩ := ha
    exact ⟨-P, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P * Q, by simp⟩
end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
