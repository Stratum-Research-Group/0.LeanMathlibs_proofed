import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteSubfieldClosure
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteCoefficients
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.CoefficientLift
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
open MvPolynomial
variable {kk : Type u} [Field kk]
theorem exists_extension_mvPolynomial_descend {g : RankOneBase kk} {B : Subfield g.Eb} (hB : IsDiscreteAlgebraicBase g B) {n r : ℕ} (G : Fin r → MvPolynomial (Fin n) g.Eb) :
    ∃ L : FiniteUniformizedExtension g B, ∃ G' : Fin r → MvPolynomial (Fin n) L.E, ∀ j, map (algebraMap L.E g.Eb) (G' j) = G j := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_coeff_mem G
  obtain ⟨L, hL⟩ := FiniteUniformizedExtension.exists_subfield_eq_closure_finset hB s
  have hc : ∀ j mm, coeff mm (G j) ∈ L.E := by
    intro j mm
    by_cases h0 : coeff mm (G j) = 0
    · rw [h0]
      exact L.E.zero_mem
    · rw [hL]
      exact Subfield.subset_closure (Or.inr (hs j mm h0))
  refine ⟨L, fun j => (exists_map_eq_of_coeff_mem L.E (G j) (hc j)).choose, fun j => ?_⟩
  exact (exists_map_eq_of_coeff_mem L.E (G j) (hc j)).choose_spec
end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
