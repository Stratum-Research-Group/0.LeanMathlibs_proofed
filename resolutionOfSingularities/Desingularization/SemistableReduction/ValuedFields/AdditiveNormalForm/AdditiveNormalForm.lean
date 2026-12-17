import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AdditiveReductionMultiplicity
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem exists_additiveNormalForm {p : ℕ} [Fact p.Prime] : additiveNormalForm.{u} p := by
  intro κ _ _ s d α hnz
  obtain ⟨r, e, ψ, ψ', d', α', hr, hre, hA, h1, h2, hadd, hL⟩ :=
    reduction_isAdditive (p := p) (Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AdditivePolynomialNormalForm.multiplicity d α) d α le_rfl (by obtain ⟨l, i, hi, h⟩ := hnz; exact ⟨l, i, hi, h⟩)
  refine ⟨r, e, ψ, ψ', d', α', hr, hre, hA, h1, h2, fun R _ _ y y' =>
    ⟨fun i => eval_add_of_isAdditive (hadd i) y y', ?_⟩⟩
  have hy := congrArg (aeval y) hL
  rw [aeval_reduction, aeval_reduction] at hy
  simpa using hy

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
