import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.SplittingInduction
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem charpoly_splits {p : ℕ} [hp : Fact p.Prime] (hPA : IsAnisotropicPolynomial.{u} p) (hNF : additiveNormalForm.{u} p)
    (hCL : lowerCocycle.{u} p) (hBasicTower : basicTower.{u}) : splitCharacter.{u} p := by
  intro κ _ _ m n T c hc hne
  obtain ⟨r, e, T', d, α, hdim, han, hch, hIm⟩ :=
    CharacteristicSplitting.splits_all hp.out hPA hNF hCL hBasicTower n T c hc
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exfalso
    subst hr
    apply hne
    have hS : T.S ∈ T.image (MvPolynomial (Fin n) κ) :=
      ⟨X, by ext a b; simp only [Matrix.map_apply, aeval_X_left_apply]⟩
    rw [(hIm _).2 _ hS, CharacteristicSplitting.addOne_length_zero]
  · exact ⟨r, e, T', d, α, hr, hdim, han, hch, fun R _ _ => hIm R⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
