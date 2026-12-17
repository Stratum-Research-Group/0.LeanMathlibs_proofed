import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.TubeLogRegularity
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem mulIdeal_eq_mul_span (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  rw [← span_mulIdeal le_rfl I J]; unfold mulIdeal spanIn; rw [Submodule.span_eq]

theorem addIdeal_eq_sup_span (I J : IdealSheaf k K) (R : Subalgebra k K) :
    addIdeal I J R = ((Submodule.span R (I R) ⊔ Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold addIdeal spanIn; rw [Submodule.span_union]

theorem image_spanIn_subset {y : Subalgebra k K} {y' : Subalgebra k K'} (h : ∀ x ∈ y, i x ∈ y') (P : Set K) :
    i '' spanIn y P ⊆ spanIn y' (i '' P) := by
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

theorem spanIn_image_eq_singleton_of_spanIn_eq {y : Subalgebra k K} {y' : Subalgebra k K'} (h : ∀ x ∈ y, i x ∈ y') {P : Set K} {f : K}
    (hp : spanIn y P = spanIn y {f}) : spanIn y' (i '' P) = spanIn y' {i f} := by
  have h1 : i '' P ⊆ spanIn y' {i f} := by
    rintro _ ⟨x, hx, rfl⟩
    have : x ∈ spanIn y {f} := hp ▸ (Submodule.subset_span hx : x ∈ Submodule.span y P)
    have := image_spanIn_subset i h {f} ⟨x, this, rfl⟩
    rwa [Set.image_singleton] at this
  have h2 : i f ∈ spanIn y' (i '' P) := by
    have : f ∈ spanIn y P := hp ▸ (Submodule.subset_span rfl : f ∈ Submodule.span y {f})
    exact image_spanIn_subset i h P ⟨f, this, rfl⟩
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]; exact h1
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h2

end

section
variable [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem isPrincipalAt_pullback_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (hc : IsCubeOneVariable A B i T N) {y : Subalgebra k A.K} {y' : Subalgebra k B.K}
    (hly : BirationalSubalgebras.IsLocalSubalgebra y) (hy : ∃ R ∈ A.space, Dominates y R) (hly' : BirationalSubalgebras.IsLocalSubalgebra y') (hy' : ∃ R'' ∈ B.space, Dominates y' R'')
    (hd : Dominates y' (y.map i)) {J : IdealSheaf k A.K} (hp : IsPrincipalAt (pullback A.space J) y) :
    IsPrincipalAt (pullback B.space (pullbackIdeal i A.space J)) y' := by
  obtain ⟨R₀, h0, d0, hF⟩ := exists_pullbackIdeal_eq_spanIn_image_of_isCubeOneVariable L hc hly' hy'
  obtain ⟨R₁, h1, d1⟩ := hy
  have e : R₁ = R₀ :=
    L.var.dom_eq A.F.var h1 h0 (isLocalSubalgebra_comap i hly') (dominates_trans (dominates_comap_of_dominates_map i hd) d1) (dominates_comap_of_dominates_map i d0)
  subst e
  obtain ⟨f, hf⟩ := hp
  rw [L.idls.pull_at A.F.var h1 hly d1] at hf
  refine ⟨i f, ?_⟩
  rw [pullback_pullbackIdeal_eq_of_isCubeOneVariable L hc hly' hy', hF J]
  exact spanIn_image_eq_singleton_of_spanIn_eq i (fun x hx => hd.1 ⟨x, hx, rfl⟩) hf

theorem isPrincipalAt_pullback_principalIdeal_pow (L : CommutativeAlgebraHypotheses k) {y' : Subalgebra k B.K} (hly' : BirationalSubalgebras.IsLocalSubalgebra y') {R'' : Subalgebra k B.K} (h'' : R'' ∈ B.space)
    (d : Dominates y' R'') (M : ℕ) : IsPrincipalAt (pullback B.space (principalIdeal (T ^ M))) y' := by
  refine ⟨T ^ M, ?_⟩
  rw [L.idls.pull_at B.F.var h'' hly' d]
  unfold principalIdeal spanIn; rw [span_span_of_le d.1]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
