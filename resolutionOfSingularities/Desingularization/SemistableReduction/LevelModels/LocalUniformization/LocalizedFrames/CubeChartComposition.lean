import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CubeChartGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {A B C : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K} {N' : ι' → ℕ}

theorem adjoin_cubeChartGenerators_comp_le (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) {R : Subalgebra vk.integer A.K} {g : A.K}
    (hg : A.F.π R = span R {g}) {R' : Subalgebra vk.integer B.K} (hd : Dominates R' (R.map (i.restrictScalars vk.integer)))
    (hDB : cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))) ≤ R') (hπ : B.F.π R' = span R' {i g}) :
    Algebra.adjoin vk.integer (cubeChartGenerators (h.comp i) R A.F.π v' N') ≤
      Algebra.adjoin vk.integer (cubeChartGenerators h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) := by
  apply adjoin_cubeGenerators_le
  · intro x hx; show h (i x) ∈ _; exact apply_mem_adjoin_cubeGenerators (apply_mem_of_dominates_map hd x hx)
  · intro a'
    obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a => rw [← hv a]; exact apply_mem_adjoin_cubeGenerators (hDB (adjoin_cubeGenerators_le_cubeCoordinateRing (variable_mem_adjoin_cubeGenerators a)))
    | inr b => exact variable_mem_adjoin_cubeGenerators (v := fun b => v' (e (Sum.inr b))) b
  · intro a' f hf
    obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a =>
      rw [← hv a, AlgHom.comp_apply, ← map_div₀]
      exact apply_mem_adjoin_cubeGenerators (hDB (adjoin_cubeGenerators_le_cubeCoordinateRing (div_variable_mem_adjoin_cubeGenerators (N := fun a => N' (e (Sum.inl a))) a hf)))
    | inr b =>
      rw [idealPow_eq_span_singleton_pow hg] at hf
      have h1 : i f ∈ idealPow B.F.π (N' (e (Sum.inr b))) R' := by
        rw [idealPow_eq_span_singleton_pow hπ]
        have := apply_mem_span_image (R' := R') (apply_mem_of_dominates_map hd) hf
        rwa [Set.image_singleton, map_pow] at this
      exact div_variable_mem_adjoin_cubeGenerators (v := fun b => v' (e (Sum.inr b))) (N := fun b => N' (e (Sum.inr b))) b h1

theorem cubeChart_le_of_cubeChart_comp_le (L : AlgebraicLemmas vk) {R : Subalgebra vk.integer A.K} {g : A.K} (hg : A.F.π R = span R {g})
    {R' : Subalgebra vk.integer B.K} (hπ : B.F.π R' = span R' {i g}) {T : Subalgebra vk.integer C.K} (hT : IsNormal T)
    (hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ T) (hMapsInto : ∀ y ∈ R', h y ∈ T) :
    cubeChart h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b))) ≤ T := by
  refine NormalizedBlowupProperties.normalization_le L.base (adjoin_cubeGenerators_le hMapsInto ?_ ?_) hT
  · intro b; exact hDC (adjoin_cubeGenerators_le_cubeCoordinateRing (variable_mem_adjoin_cubeGenerators (e (Sum.inr b))))
  · intro b f hf
    rw [idealPow_eq_span_singleton_pow hπ] at hf
    have h1 := apply_mem_span_image (R' := T) hMapsInto hf
    rw [Set.image_singleton, map_pow] at h1
    rw [div_eq_mul_inv]
    refine NormalizedBlowupProperties.mul_mem_of_mem_span le_rfl ?_ h1
    rintro x rfl
    have hm : g ^ N' (e (Sum.inr b)) ∈ idealPow A.F.π (N' (e (Sum.inr b))) R := by
      rw [idealPow_eq_span_singleton_pow hg]; exact Submodule.subset_span rfl
    have := hDC (adjoin_cubeGenerators_le_cubeCoordinateRing (div_variable_mem_adjoin_cubeGenerators (i := h.comp i) (e (Sum.inr b)) hm))
    rw [← div_eq_mul_inv]; simpa [map_pow] using this

theorem map_mem_cubeChart_comp (L : AlgebraicLemmas vk) (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) (R : Subalgebra vk.integer A.K) :
    ∀ x ∈ cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))), h x ∈ cubeChart (h.comp i) R A.F.π v' N' := by
  intro x hx
  unfold cubeChart at *
  rw [mem_normalization_iff, L.base.normal_val] at hx ⊢
  intro O hO hXO
  refine hx (O.comap (h.restrictScalars vk.integer)) (isValuationSubalgebra_comap (i := h) hO) (adjoin_cubeGenerators_le ?_ ?_ ?_)
  · intro y hy; exact hXO (apply_mem_adjoin_cubeGenerators (i := h.comp i) hy)
  · intro a; show h (v a) ∈ O; rw [hv]; exact hXO (variable_mem_adjoin_cubeGenerators _)
  · intro a f hf; show h (i f / v a) ∈ O; rw [map_div₀, hv]
    exact hXO (div_variable_mem_adjoin_cubeGenerators (i := h.comp i) (e (Sum.inl a)) hf)

theorem boundaryIdeal_eq_span_of_dominates (L : AlgebraicLemmas vk) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a)))) {R : Subalgebra vk.integer A.K}
    (hR : R ∈ A.F.X) {g : A.K} (hg : A.F.π R = span R {g}) {R' : Subalgebra vk.integer B.K} (hR'B : R' ∈ B.F.X)
    (hd' : Dominates R' (R.map (i.restrictScalars vk.integer))) : B.F.π R' = span R' {i g} := by
  rw [hb.π_eq R' hR'B, pullbackIdeal_eq_span_image_of_dominates L.var A.F.var i hR (NormalizedBlowupUniversalProperty.isLocalSubalgebra_of_isSeparatedVariety L.base L.var B.F.var hR'B) hd', hg,
    span_image_span_singleton (apply_mem_of_dominates_map hd')]
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
