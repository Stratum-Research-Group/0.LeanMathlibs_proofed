import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

open MvPolynomial

theorem exists_finset_coeff_mem {Eb : Type*} [Field Eb] {n r : ℕ} (G : Fin r → MvPolynomial (Fin n) Eb) :
    ∃ s : Finset Eb, ∀ j mm, coeff mm (G j) ≠ 0 → coeff mm (G j) ∈ s := by
  classical
  refine ⟨Finset.univ.biUnion fun j => (G j).coeffs, fun j mm h => ?_⟩
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
  first
    | exact coeff_mem_coeffs _ h
    | exact coeff_mem_coeffs h

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
