import Desingularization.LogResolution.OrthonormalPBasis.OccurringVariables
open MvPolynomial Desingularization.LogResolution.AdditivePolynomials.AdditiveNormalForm

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem additivePolynomialNormalForm {p : ℕ} [Fact p.Prime] : AdditivePolynomialNormalForm.{u} p := by
  intro κ _ _ s d α hnz
  obtain ⟨r, e, ψ, ψ', d', α', hr, hre, hA, h1, h2, hadd, hL⟩ :=
    hasAdditiveNormalForm_of_exists_variableOccurs (p := p) (occurringDegreeSum d α) d α le_rfl (by obtain ⟨l, i, hi, h⟩ := hnz; exact ⟨l, i, hi, h⟩)
  refine ⟨r, e, ψ, ψ', d', α', hr, hre, hA, h1, h2, fun R _ _ y y' =>
    ⟨fun i => aeval_add_of_isAdditive (hadd i) y y', ?_⟩⟩
  have key := congrArg (aeval y) hL
  rw [map_evalAdditivePolynomial, map_evalAdditivePolynomial] at key
  simpa using key

end Desingularization.LogResolution.AdditivePolynomials
