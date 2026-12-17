import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

open MvPolynomial

theorem exists_map_eq_of_coeff_mem {Eb : Type*} [Field Eb] (E : Subfield Eb) {n : ℕ}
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

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
