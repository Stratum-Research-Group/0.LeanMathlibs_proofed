import Desingularization.SemistableReduction.CubeCharts.InvariantUnderUnitBall
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_map_equiv (κ : K ≃ₐ[k] K') (R : Subalgebra k K) (x : K') :
    x ∈ R.map (κ : K →ₐ[k] K') ↔ κ.symm x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

theorem isUnitIn_map_equiv (κ : K ≃ₐ[k] K') (R : Subalgebra k K) (x : K') :
    Desingularization.LogRegularModels.IsUnitIn (R.map (κ : K →ₐ[k] K')) x ↔ Desingularization.LogRegularModels.IsUnitIn R (κ.symm x) := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  simp only [mem_map_equiv, map_inv₀, ne_eq, map_eq_zero_iff _ κ.symm.injective]

noncomputable def pointMapEquiv (κ : K ≃ₐ[k] K') (w : Desingularization.LogRegularModels.SeminormPoint k K) : Desingularization.LogRegularModels.SeminormPoint k K' where
  R := w.R.map (κ : K →ₐ[k] K')
  v := fun x => w.v (κ.symm x)
  junk := fun x hx => w.junk _ (fun h => hx ((mem_map_equiv κ w.R x).2 h))
  nonneg := fun x => w.nonneg _
  one := by simp [w.one]
  mul := fun x hx y hy => by
    rw [map_mul]; exact w.mul _ ((mem_map_equiv κ _ _).1 hx) _ ((mem_map_equiv κ _ _).1 hy)
  add := fun x hx y hy => by
    rw [map_add]; exact w.add _ ((mem_map_equiv κ _ _).1 hx) _ ((mem_map_equiv κ _ _).1 hy)
  triv := fun c => by rw [AlgEquiv.commutes]; exact w.triv c
  supp := fun x hx => by
    rw [isUnitIn_map_equiv]; exact w.supp _ ((mem_map_equiv κ _ _).1 hx)

theorem isRestriction_pointMapEquiv (κ : K ≃ₐ[k] K') (w : Desingularization.LogRegularModels.SeminormPoint k K) : IsRestriction (κ : K →ₐ[k] K') (pointMapEquiv κ w) w := by
  refine ⟨?_, fun f => ?_⟩
  · ext x
    simp only [Subalgebra.mem_comap]
    rw [show ((κ : K →ₐ[k] K') x) = κ x from rfl]
    simp [pointMapEquiv]
  · simp [pointMapEquiv]

theorem isLocalizationOf_map (κ : K ≃ₐ[k] K') {A R : Subalgebra k K} (h : IsLocalizationOf A R) :
    IsLocalizationOf (A.map (κ : K →ₐ[k] K')) (R.map (κ : K →ₐ[k] K')) := by
  refine ⟨Subalgebra.map_mono h.1, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, he⟩ := h.2 _ ((mem_map_equiv κ R x).1 hx)
  refine ⟨κ a, (mem_map_equiv κ A _).2 (by simpa using ha), κ b,
    (mem_map_equiv κ A _).2 (by simpa using hb),
    (isUnitIn_map_equiv κ R _).2 (by simpa using hu), ?_⟩
  rw [← map_div₀, ← he]
  simp

theorem isGaussExtension_map (κ : K ≃ₐ[k] K') {K₀ : Type u} [Field K₀] [Algebra k K₀] {ι : Type} {i : K₀ →ₐ[k] K}
    {v : ι → K} {c : ι → ℝ} {η : Desingularization.LogRegularModels.SeminormPoint k K₀} {ζ : Desingularization.LogRegularModels.SeminormPoint k K} (h : IsGaussExtension i v c η ζ) :
    IsGaussExtension ((κ : K →ₐ[k] K').comp i) (fun a => κ (v a)) c η (pointMapEquiv κ ζ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, fun f => ?_⟩, ?_, fun a => ?_, fun P hP d => ?_⟩
  · rw [h1.1]
    ext x
    simp [pointMapEquiv, mem_map_equiv]
  · rw [h1.2]
    simp [pointMapEquiv]
  · have := isLocalizationOf_map κ h2
    rw [AlgHom.map_adjoin, Set.image_union, Set.image_image, ← Set.range_comp] at this
    exact this
  · simp [pointMapEquiv, h3]
  · have e : MvPolynomial.eval₂ (((κ : K →ₐ[k] K').comp i : K₀ →ₐ[k] K') : K₀ →+* K') (fun a => κ (v a)) P
        = κ (MvPolynomial.eval₂ (i : K₀ →+* K) v P) := by
      rw [show (κ (MvPolynomial.eval₂ (i : K₀ →+* K) v P))
          = ((κ : K →+* K') (MvPolynomial.eval₂ (i : K₀ →+* K) v P)) from rfl,
        MvPolynomial.eval₂_comp_left]
      rfl
    simp only [pointMapEquiv, e, AlgEquiv.symm_apply_apply]
    exact h4 P hP d
end
