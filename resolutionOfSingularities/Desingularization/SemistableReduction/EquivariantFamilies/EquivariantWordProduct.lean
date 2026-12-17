import Desingularization.SemistableReduction.EquivariantFamilies.PointsOverValuation
open Set

namespace Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem extendsEquivariantly_apply_eq_of_index_eq (hExt : ExtendsEquivariantly S R sh u h) {y₀ y₁ : Y} (hxi : S.xi y₀ = S.xi y₁)
    {α : Fin (M * N) → κ} (hα : MvPolynomial.aeval α (u y₀) ≠ 0) (s : κ) (z : Y)
    (hz0 : S.xi z = S.xi y₀) (hz1 : S.xi z = S.xi y₁) :
    ((h y₁ α s).1 ⟨z, hz1⟩).1 = ((h y₀ α s).1 ⟨z, hz0⟩).1 := by
  obtain ⟨g, hg, hgy⟩ := S.Gp_trans y₀ y₁ hxi
  subst hgy
  have hres : S.res g = 1 := S.Gp_res g hg
  set w : S.Fiber y₀ := ⟨g⁻¹ • z, by rw [S.xi_smul, S.Gp_xi _ (inv_mem hg), hz0]⟩ with hw
  have h1 := hExt.smul g y₀ α s w ⟨z, hz1⟩ hα (by simp [w])
  simp only [hres, AlgEquiv.one_apply] at h1
  have h2 := (h y₀ α s).2.1 g hg w ⟨z, hz0⟩ (by simp [w])
  rw [h1, h2]

end Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
