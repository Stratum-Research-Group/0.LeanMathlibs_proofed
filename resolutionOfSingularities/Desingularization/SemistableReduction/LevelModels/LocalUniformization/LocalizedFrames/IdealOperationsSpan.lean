import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.TubeLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem idealMul_eq_mul_span (I J : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    idealMul I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  rw [← span_idealMul le_rfl I J]; unfold idealMul span; rw [Submodule.span_eq]

theorem idealAdd_eq_sup_span (I J : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    idealAdd I J R = ((Submodule.span R (I R) ⊔ Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold idealAdd span; rw [Submodule.span_union]

theorem image_span_subset_span_image {y : Subalgebra vk.integer K} {y' : Subalgebra vk.integer K'} (h : ∀ x ∈ y, i x ∈ y') (P : Set K) :
    i '' span y P ⊆ span y' (i '' P) := by
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ Submodule.span y P at hx
  change i x ∈ Submodule.span y' (i '' P)
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have e : i (r • x) = (⟨i r, h r r.2⟩ : y') • i x := by
      change i ((r : K) * x) = i r * i x; rw [map_mul]
    rw [e]; exact Submodule.smul_mem _ _ a

theorem span_image_eq_span_singleton {y : Subalgebra vk.integer K} {y' : Subalgebra vk.integer K'} (h : ∀ x ∈ y, i x ∈ y') {P : Set K} {f : K}
    (hp : span y P = span y {f}) : span y' (i '' P) = span y' {i f} := by
  have h1 : i '' P ⊆ span y' {i f} := by
    rintro _ ⟨x, hx, rfl⟩
    have : x ∈ span y {f} := hp ▸ (Submodule.subset_span hx : x ∈ Submodule.span y P)
    have := image_span_subset_span_image i h {f} ⟨x, this, rfl⟩
    rwa [Set.image_singleton] at this
  have h2 : i f ∈ span y' (i '' P) := by
    have : f ∈ span y P := hp ▸ (Submodule.subset_span rfl : f ∈ Submodule.span y {f})
    exact image_span_subset_span_image i h P ⟨f, this, rfl⟩
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]; exact h1
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h2

end

section
variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem isPrincipalAt_pullback_pullbackIdeal (L : AlgebraicLemmas vk) (hc : IsCubeInOneVariable A B i T N) {y : Subalgebra vk.integer A.K} {y' : Subalgebra vk.integer B.K}
    (hly : CommutativeAlgebra.IsLocalSubalgebra y) (hy : ∃ R ∈ A.variety, Dominates y R) (hly' : CommutativeAlgebra.IsLocalSubalgebra y') (hy' : ∃ R'' ∈ B.variety, Dominates y' R'')
    (hd : Dominates y' (y.map (i.restrictScalars vk.integer))) {J : IdealSheaf vk A.K} (hp : IsPrincipalAt (pullback A.variety J) y) :
    IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety J)) y' := by
  obtain ⟨R₀, h0, d0, hF⟩ := exists_pullbackIdeal_eq_span_of_isCubeInOneVariable L hc hly' hy'
  obtain ⟨R₁, h1, d1⟩ := hy
  have e : R₁ = R₀ :=
    L.var.dom_eq A.F.var h1 h0 (isLocalSubalgebra_comap i hly') (dominates_trans (dominates_comap i hd) d1) (dominates_comap i d0)
  subst e
  obtain ⟨f, hf⟩ := hp
  rw [L.idls.pull_at A.F.var h1 hly d1] at hf
  refine ⟨i f, ?_⟩
  rw [pullback_pullbackIdeal_eq_of_isCubeInOneVariable L hc hly' hy', hF J]
  exact span_image_eq_span_singleton i (fun x hx => hd.1 ⟨x, hx, rfl⟩) hf

theorem isPrincipalAt_pullback_principalIdeal_pow (L : AlgebraicLemmas vk) {y' : Subalgebra vk.integer B.K} (hly' : CommutativeAlgebra.IsLocalSubalgebra y') {R'' : Subalgebra vk.integer B.K} (h'' : R'' ∈ B.variety)
    (d : Dominates y' R'') (M : ℕ) : IsPrincipalAt (pullback B.variety (principalIdeal (T ^ M))) y' := by
  refine ⟨T ^ M, ?_⟩
  rw [L.idls.pull_at B.F.var h'' hly' d]
  unfold principalIdeal span; rw [span_span_of_le d.1]

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
