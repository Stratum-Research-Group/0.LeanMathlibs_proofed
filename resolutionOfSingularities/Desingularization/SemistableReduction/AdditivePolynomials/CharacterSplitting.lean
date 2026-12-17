import Desingularization.SemistableReduction.AdditivePolynomials.AdditiveSplitting
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem existsCharacterSplitting_of_polyMapToAnisotropicKernelConstant {p : ℕ} [hp : Fact p.Prime] (hPA : PolyMapToAnisotropicKernelConstant.{u} p) (hNF : AdditivePolyNormalForm.{u} p)
    (hCL : CocycleIsCoboundaryOfAnisotropic.{u} p) (hUnitriangularTowers : UnitriangularTowersAndMonicTriangularBases.{u}) : ExistsCharacterSplitting.{u} p := by
  intro κ _ _ m n T c hc hne
  obtain ⟨r, e, T', d, α, hdim, han, hch, hIm⟩ :=
    CharacterSplitting.splitsAsAdditive_of_isCharacter hp.out hPA hNF hCL hUnitriangularTowers n T c hc
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exfalso
    subst hr
    apply hne
    have hS : T.S ∈ T.points (MvPolynomial (Fin n) κ) :=
      ⟨X, by ext a b; simp only [Matrix.map_apply, aeval_X_left_apply]⟩
    rw [(hIm _).2 _ hS, CharacterSplitting.additivePolyEval_fin_zero]
  · exact ⟨r, e, T', d, α, hr, hdim, han, hch, fun R _ _ => hIm R⟩

end Desingularization.SemistableReduction.AdditivePolynomials
