import Desingularization.SemistableReduction.AdditivePolynomials.ActiveDegreeInduction
open MvPolynomial Desingularization.SemistableReduction.AdditivePolynomials.AdditivePolynomialNormalForm

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem additivePolyNormalForm_of_prime {p : ℕ} [Fact p.Prime] : AdditivePolyNormalForm.{u} p := by
  intro κ _ _ s d α hnz
  obtain ⟨r, e, ψ, ψ', d', α', hr, hre, hA, h1, h2, hadd, hL⟩ :=
    hasAnisotropicNormalForm_of_exists_variableOccurs (p := p) (activeDegreeSum d α) d α le_rfl (by obtain ⟨l, i, hi, h⟩ := hnz; exact ⟨l, i, hi, h⟩)
  refine ⟨r, e, ψ, ψ', d', α', hr, hre, hA, h1, h2, fun R _ _ y y' =>
    ⟨fun i => aeval_add_of_isAdditive (hadd i) y y', ?_⟩⟩
  have key := congrArg (aeval y) hL
  rw [map_additivePolyEval, map_additivePolyEval] at key
  simpa using key

end Desingularization.SemistableReduction.AdditivePolynomials
