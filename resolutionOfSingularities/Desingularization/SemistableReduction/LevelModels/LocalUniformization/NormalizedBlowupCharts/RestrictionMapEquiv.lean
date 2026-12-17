import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogRefinementInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_map_iff (κ : K ≃ₐ[k] K') (R : Subalgebra vk.integer K) (x : K') :
    x ∈ R.map ((κ : K →ₐ[k] K').restrictScalars vk.integer) ↔ κ.symm x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

theorem isUnitIn_map_iff (κ : K ≃ₐ[k] K') (R : Subalgebra vk.integer K) (x : K') :
    IsUnitIn (R.map ((κ : K →ₐ[k] K').restrictScalars vk.integer)) x ↔ IsUnitIn R (κ.symm x) := by
  unfold IsUnitIn
  simp only [mem_map_iff, map_inv₀, ne_eq, map_eq_zero_iff _ κ.symm.injective]

noncomputable def mapEquiv (κ : K ≃ₐ[k] K') (w : GlobalPrincipalization.SeminormPoint vk K) : GlobalPrincipalization.SeminormPoint vk K' where
  R := w.R.map ((κ : K →ₐ[k] K').restrictScalars vk.integer)
  v := fun x => w.v (κ.symm x)
  junk := fun x hx => w.junk _ (fun h => hx ((mem_map_iff κ w.R x).2 h))
  nonneg := fun x => w.nonneg _
  one := by simp [w.one]
  mul := fun x hx y hy => by
    rw [map_mul]; exact w.mul _ ((mem_map_iff κ _ _).1 hx) _ ((mem_map_iff κ _ _).1 hy)
  add := fun x hx y hy => by
    rw [map_add]; exact w.add _ ((mem_map_iff κ _ _).1 hx) _ ((mem_map_iff κ _ _).1 hy)
  triv := w.triv.imp (fun h c => by rw [AlgEquiv.commutes]; exact h c)
    (fun h c hc => by rw [AlgEquiv.commutes]; exact h c hc)
  supp := fun x hx => by
    rw [isUnitIn_map_iff]; exact w.supp _ ((mem_map_iff κ _ _).1 hx)

theorem isRestriction_mapEquiv (κ : K ≃ₐ[k] K') (w : GlobalPrincipalization.SeminormPoint vk K) : IsRestriction (κ : K →ₐ[k] K') (mapEquiv κ w) w := by
  refine ⟨?_, fun f => ?_⟩
  · ext x
    show x ∈ w.R ↔ κ x ∈ w.R.map ((κ : K →ₐ[k] K').restrictScalars vk.integer)
    rw [mem_map_iff]
    simp
  · simp [mapEquiv]

theorem isLocalizationOf_map (κ : K ≃ₐ[k] K') {A R : Subalgebra vk.integer K} (h : IsLocalizationOf A R) :
    IsLocalizationOf (A.map ((κ : K →ₐ[k] K').restrictScalars vk.integer)) (R.map ((κ : K →ₐ[k] K').restrictScalars vk.integer)) := by
  refine ⟨Subalgebra.map_mono h.1, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, he⟩ := h.2 _ ((mem_map_iff κ R x).1 hx)
  refine ⟨κ a, (mem_map_iff κ A _).2 (by simpa using ha), κ b, (mem_map_iff κ A _).2 (by simpa using hb),
    (isUnitIn_map_iff κ R _).2 (by simpa using hu), ?_⟩
  rw [← map_div₀, ← he]
  simp

theorem isGaussExtension_mapEquiv (κ : K ≃ₐ[k] K') {K₀ : Type u} [Field K₀] [Algebra k K₀] {ι : Type} {i : K₀ →ₐ[k] K}
    {v : ι → K} {c : ι → ℝ} {η : GlobalPrincipalization.SeminormPoint vk K₀} {ζ : GlobalPrincipalization.SeminormPoint vk K} (h : IsGaussExtension i v c η ζ) :
    IsGaussExtension ((κ : K →ₐ[k] K').comp i) (fun a => κ (v a)) c η (mapEquiv κ ζ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, fun f => ?_⟩, ?_, fun a => ?_, fun P hP d => ?_⟩
  · rw [h1.1]; ext x; simp [mapEquiv, mem_map_iff]
  · rw [h1.2]; simp [mapEquiv]
  · have := isLocalizationOf_map κ h2
    rw [AlgHom.map_adjoin, Set.image_union, Set.image_image, ← Set.range_comp] at this
    exact this
  · simp [mapEquiv, h3]
  · have e : MvPolynomial.eval₂ (((κ : K →ₐ[k] K').comp i : K₀ →ₐ[k] K') : K₀ →+* K') (fun a => κ (v a)) P
        = κ (MvPolynomial.eval₂ (i : K₀ →+* K) v P) := by
      rw [show (κ (MvPolynomial.eval₂ (i : K₀ →+* K) v P)) = ((κ : K →+* K') (MvPolynomial.eval₂ (i : K₀ →+* K) v P)) from rfl,
        MvPolynomial.eval₂_comp_left]
      rfl
    simp only [mapEquiv, e, AlgEquiv.symm_apply_apply]
    exact h4 P hP d
end
