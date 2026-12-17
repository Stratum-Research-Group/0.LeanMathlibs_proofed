import Mathlib
namespace Desingularization.SemistableReduction.LevelSubrings

open MvPolynomial

theorem exists_aeval_map_eq_of_mem_closure {k Eb K : Type*} [Field k] [Field Eb] [Field K] [Algebra k Eb] [Algebra Eb K]
    (E : IntermediateField k Eb) {n : ℕ} (x : Fin n → K) {y : K}
    (hy : y ∈ Subring.closure (algebraMap Eb K '' (E : Set Eb) ∪ Set.range x)) :
    ∃ P : MvPolynomial (Fin n) E, aeval x (map (algebraMap E Eb) P) = y := by
  induction hy using Subring.closure_induction with
  | mem z hz =>
    rcases hz with ⟨c, hc, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨C ⟨c, hc⟩, by simp⟩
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

end Desingularization.SemistableReduction.LevelSubrings
