import Desingularization.LogResolution.ContractionFlows.BoundedCoefficientSubstitution
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

section
variable {R : Type u} [CommRing R]

lemma subst_rename {σ τ υ : Type} (f : σ → τ) [Filter.TendstoCofinite f]
    {a : τ → MvPowerSeries υ R} (ha : HasSubst a) (g : MvPowerSeries σ R) :
    subst a (rename f g) = subst (a ∘ f) g := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp f) ha]
  congr 1
  funext s
  simp [subst_X ha]

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P]

noncomputable def renameVars {σ τ : Type} (e : σ ≃ τ) (Ψ : L →ₐ[k] MvPowerSeries τ P) :
    L →ₐ[k] MvPowerSeries σ P :=
  ((rename (R := P) e.symm).restrictScalars k).comp Ψ

lemma renameVars_apply {σ τ : Type} (e : σ ≃ τ) (Ψ : L →ₐ[k] MvPowerSeries τ P) (h : L) :
    renameVars e Ψ h = rename e.symm (Ψ h) := rfl

lemma coeff_renameVars {σ τ : Type} (e : σ ≃ τ) (Ψ : L →ₐ[k] MvPowerSeries τ P) (h : L) (I : σ →₀ ℕ) :
    coeff I (renameVars e Ψ h) = coeff (Finsupp.mapDomain e I) (Ψ h) :=
  coeff_rename_symm e (Ψ h) I

theorem isFiberSystem_renameVars {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (e : σ ≃ τ)
    {B : IntermediateField k L} {y : τ → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries τ P}
    (hF : IsFiberSystem B y η Ψ) : IsFiberSystem B (y ∘ e) η (renameVars e Ψ) where
  ctr :=
    { const := fun h => by rw [renameVars_apply, constantCoeff_rename]; exact hF.ctr.const h
      contr := fun h I => by rw [coeff_renameVars]; exact hF.ctr.contr h _
      cst := fun b hb => by rw [renameVars_apply, hF.ctr.cst b hb, rename_C] }
  et := by
    have hm : (Matrix.of fun a b => coeff (Finsupp.single b 1) (renameVars e Ψ ((y ∘ e) a))) =
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))).submatrix e e := by
      ext a b
      simp [coeff_renameVars, Finsupp.mapDomain_single]
    have := hF.et
    unfold jacobianAtOrigin at this ⊢
    rw [hm, Matrix.det_submatrix_equiv_self]
    exact this
  univ := by
    intro Q _ _ _ i hi σ' _ Ψ' hctr
    obtain ⟨τ₀, hτ, heq⟩ := hF.univ Q i hi σ' Ψ' hctr
    refine ⟨τ₀ ∘ e, fun m => hτ (e m), fun h => ?_⟩
    have hs : HasSubst (τ₀ ∘ e) := hasSubst_of_constantCoeff_zero fun m => (hτ (e m)).2
    rw [heq h, renameVars_apply, ← rename_map, subst_rename _ hs]
    congr 1
    funext s
    simp

end

end Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem
