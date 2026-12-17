import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
namespace Desingularization.SemistableReduction.LevelSubrings

open MvPolynomial

theorem exists_map_eq_of_coeff_mem {k Eb : Type*} [Field k] [Field Eb] [Algebra k Eb] (E : IntermediateField k Eb) {n : ℕ}
    (G : MvPolynomial (Fin n) Eb) (h : ∀ mm, coeff mm G ∈ E) :
    ∃ G' : MvPolynomial (Fin n) E, map (algebraMap E Eb) G' = G := by
  classical
  have hmem : G ∈ Set.range
      (map (algebraMap E Eb) : MvPolynomial (Fin n) E → MvPolynomial (Fin n) Eb) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨mm, _, rfl⟩ := (MvPolynomial.mem_coeffs_iff).mp hy
    exact ⟨⟨_, h mm⟩, rfl⟩
  obtain ⟨G', hG'⟩ := hmem
  exact ⟨G', hG'⟩

end Desingularization.SemistableReduction.LevelSubrings
