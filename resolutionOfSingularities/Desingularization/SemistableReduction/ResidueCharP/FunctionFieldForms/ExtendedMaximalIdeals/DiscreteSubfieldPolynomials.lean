import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SubfieldFiniteClosure
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FinsetCoefficients
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SubfieldLift
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open MvPolynomial
variable {kk : Type u} [Field kk]
theorem exists_discreteSubfield_polynomials_map_eq (g : RankOneBase kk) {n r : ℕ} (G : Fin r → MvPolynomial (Fin n) g.Eb) :
    ∃ L : DiscreteSubfield g, ∃ G' : Fin r → MvPolynomial (Fin n) L.E, ∀ j, map (algebraMap L.E g.Eb) (G' j) = G j := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_coeff_mem G
  obtain ⟨L, hL⟩ := DiscreteSubfield.exists_subfield_eq_closure_finset g s
  have hc : ∀ j mm, coeff mm (G j) ∈ L.E := by
    intro j mm
    by_cases h0 : coeff mm (G j) = 0
    · rw [h0]
      exact L.E.zero_mem
    · rw [hL]
      exact Subfield.subset_closure (Or.inr (hs j mm h0))
  exact ⟨L, fun j => (exists_map_subfield_eq_of_coeff_mem L.E (G j) (hc j)).choose,
    fun j => (exists_map_subfield_eq_of_coeff_mem L.E (G j) (hc j)).choose_spec⟩
end Desingularization.SemistableReduction.LevelIdeals
