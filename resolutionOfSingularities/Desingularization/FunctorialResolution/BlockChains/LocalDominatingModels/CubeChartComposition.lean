import Desingularization.SemistableReduction.LocalDominatingModels.CubeChartComposition
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.IsCubeOfComp
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] {A B C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K} {N' : ι' → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.adjoin_cubeChartGenerators_comp_le (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) {R : Subalgebra k A.K} {g : A.K}
    (hg : A.F.π R = Desingularization.LogRegularModels.spanIn R {g}) {R' : Subalgebra k B.K} (hd : Desingularization.LogRegularModels.Dominates R' (R.map i))
    (hDB : cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))) ≤ R') (hπ : B.F.π R' = Desingularization.LogRegularModels.spanIn R' {i g}) :
    Algebra.adjoin k (cubeChartGenerators (h.comp i) R A.F.π v' N') ≤
      Algebra.adjoin k (cubeChartGenerators h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) := by
  apply adjoin_generators_le
  · intro x hx
    show h (i x) ∈ _
    exact apply_mem_adjoin_generators (apply_mem_of_dominates_map hd x hx)
  · intro a'
    obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a =>
      rw [← hv a]
      exact apply_mem_adjoin_generators (hDB (adjoin_generators_le_cubeChart (var_mem_adjoin_generators a)))
    | inr b => exact var_mem_adjoin_generators (v := fun b => v' (e (Sum.inr b))) b
  · intro a' f hf
    obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a =>
      rw [← hv a, AlgHom.comp_apply, ← map_div₀]
      exact apply_mem_adjoin_generators (hDB (adjoin_generators_le_cubeChart (apply_div_var_mem_adjoin_generators (N := fun a => N' (e (Sum.inl a))) a hf)))
    | inr b =>
      rw [idealPow_eq_spanIn_pow_of_eq_spanIn_singleton hg] at hf
      have h1 : i f ∈ powIdeal B.F.π (N' (e (Sum.inr b))) R' := by
        rw [idealPow_eq_spanIn_pow_of_eq_spanIn_singleton hπ]
        have := apply_mem_spanIn_image (R' := R') (apply_mem_of_dominates_map hd) hf
        rwa [Set.image_singleton, map_pow] at this
      exact apply_div_var_mem_adjoin_generators (v := fun b => v' (e (Sum.inr b))) (N := fun b => N' (e (Sum.inr b))) b h1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.cubeChart_le_of_comp_le (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {R : Subalgebra k A.K} {g : A.K} (hg : A.F.π R = Desingularization.LogRegularModels.spanIn R {g})
    {R' : Subalgebra k B.K} (hπ : B.F.π R' = Desingularization.LogRegularModels.spanIn R' {i g}) {T : Subalgebra k C.K} (hT : IsNormal T)
    (hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ T) (hMapsInto : ∀ y ∈ R', h y ∈ T) :
    cubeChart h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b))) ≤ T := by
  refine NormalizedBlowupChartDescription.normalize_le L.base (adjoin_generators_le hMapsInto ?_ ?_) hT
  · intro b
    exact hDC (adjoin_generators_le_cubeChart (var_mem_adjoin_generators (e (Sum.inr b))))
  · intro b f hf
    rw [idealPow_eq_spanIn_pow_of_eq_spanIn_singleton hπ] at hf
    have h1 := apply_mem_spanIn_image (R' := T) hMapsInto hf
    rw [Set.image_singleton, map_pow] at h1
    rw [div_eq_mul_inv]
    refine NormalizedBlowupChartDescription.mul_mem_of_mem_spanIn le_rfl ?_ h1
    rintro x rfl
    have hm : g ^ N' (e (Sum.inr b)) ∈ powIdeal A.F.π (N' (e (Sum.inr b))) R := by
      rw [idealPow_eq_spanIn_pow_of_eq_spanIn_singleton hg]
      exact Submodule.subset_span rfl
    have := hDC (adjoin_generators_le_cubeChart (apply_div_var_mem_adjoin_generators (i := h.comp i) (e (Sum.inr b)) hm))
    rw [← div_eq_mul_inv]
    simpa [map_pow] using this

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.map_mem_cubeChart_comp (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) (R : Subalgebra k A.K) :
    ∀ x ∈ cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))), h x ∈ cubeChart (h.comp i) R A.F.π v' N' := by
  intro x hx
  unfold cubeChart at *
  rw [mem_normalization_iff, L.base.normal_val] at hx ⊢
  intro O hO hXO
  refine hx (O.comap h) (isValuationRing_comap hO) (adjoin_generators_le ?_ ?_ ?_)
  · intro y hy
    exact hXO (apply_mem_adjoin_generators (i := h.comp i) hy)
  · intro a
    show h (v a) ∈ O
    rw [hv]
    exact hXO (var_mem_adjoin_generators _)
  · intro a f hf
    show h (i f / v a) ∈ O
    rw [map_div₀, hv]
    exact hXO (apply_div_var_mem_adjoin_generators (i := h.comp i) (e (Sum.inl a)) hf)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.boundaryIdeal_eq_spanIn_map_of_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun a => N' (e (Sum.inl a)))) {R : Subalgebra k A.K}
    (hR : R ∈ A.F.X) {g : A.K} (hg : A.F.π R = Desingularization.LogRegularModels.spanIn R {g}) {R' : Subalgebra k B.K} (hR'B : R' ∈ B.F.X)
    (hd' : Desingularization.LogRegularModels.Dominates R' (R.map i)) : B.F.π R' = Desingularization.LogRegularModels.spanIn R' {i g} := by
  rw [hb.π_eq R' hR'B, pullAlong_eq_spanIn_image L.var A.F.var i hR (NormalizedBlowupProperties.isLocalSubalgebra_of_mem_variety L.base L.var B.F.var hR'B) hd', hg,
    spanIn_image_spanIn_singleton (apply_mem_of_dominates_map hd')]

end Desingularization.SemistableReduction.Cubes.IsCubeOfComp
