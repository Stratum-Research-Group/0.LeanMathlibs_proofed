import Desingularization.LogResolution.OrthonormalPBasis.AdditiveSplitting
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem characterSplitsAnisotropically {p : ℕ} [hp : Fact p.Prime] (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) (hNF : AdditivePolynomialNormalForm.{u} p)
    (hCL : CoboundaryOfAnisotropicImageCoboundary.{u} p) (hUnitriangularTowers : UnipotentTowerIntegralBasisProperties.{u}) : CharacterSplitsAnisotropically.{u} p := by
  intro κ _ _ m n T c hc hne
  obtain ⟨r, e, T', d, α, hdim, han, hch, hIm⟩ :=
    AdditiveSplitting.existsAdditiveSplitting_of_isCharacter hp.out hPA hNF hCL hUnitriangularTowers n T c hc
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exfalso
    subst hr
    apply hne
    have hS : T.S ∈ T.points (MvPolynomial (Fin n) κ) :=
      ⟨X, by ext a b; simp only [Matrix.map_apply, aeval_X_left_apply]⟩
    rw [(hIm _).2 _ hS, AdditiveSplitting.evalAdditivePolynomial_of_fin_zero]
  · exact ⟨r, e, T', d, α, hr, hdim, han, hch, fun R _ _ => hIm R⟩

end Desingularization.LogResolution.AdditivePolynomials
