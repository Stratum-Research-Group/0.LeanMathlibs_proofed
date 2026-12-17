import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeChart
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {A B C : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K} {N' : ι' → ℕ}

theorem adjoin_chartGenerators_comp_le (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) {R : Subalgebra k A.K} {g : A.K}
    (hg : A.F.π R = spanIn R {g}) {R' : Subalgebra k B.K} (hd : Dominates R' (R.map i))
    (hDB : cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))) ≤ R') (hπ : B.F.π R' = spanIn R' {i g}) :
    Algebra.adjoin k (chartGenerators (h.comp i) R A.F.π v' N') ≤
      Algebra.adjoin k (chartGenerators h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b)))) := by
  apply adjoin_chartGenerators_le
  · intro x hx
    show h (i x) ∈ _
    exact map_mem_adjoin_chartGenerators (map_mem_of_dominates hd x hx)
  · intro a'
    obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a =>
      rw [← hv a]
      exact map_mem_adjoin_chartGenerators (hDB (adjoin_chartGenerators_le_cubeChart (v_mem_adjoin_chartGenerators a)))
    | inr b => exact v_mem_adjoin_chartGenerators (v := fun b => v' (e (Sum.inr b))) b
  · intro a' f hf
    obtain ⟨c, rfl⟩ := e.surjective a'
    cases c with
    | inl a =>
      rw [← hv a, AlgHom.comp_apply, ← map_div₀]
      exact map_mem_adjoin_chartGenerators (hDB (adjoin_chartGenerators_le_cubeChart (div_mem_adjoin_chartGenerators (N := fun a => N' (e (Sum.inl a))) a hf)))
    | inr b =>
      rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hg] at hf
      have h1 : i f ∈ powIdeal B.F.π (N' (e (Sum.inr b))) R' := by
        rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hπ]
        have hs := map_mem_spanIn_image (R' := R') (map_mem_of_dominates hd) hf
        rwa [Set.image_singleton, map_pow] at hs
      exact div_mem_adjoin_chartGenerators (v := fun b => v' (e (Sum.inr b))) (N := fun b => N' (e (Sum.inr b))) b h1

theorem cubeChart_le_of_cubeChart_comp_le (L : CommutativeAlgebraHypotheses k) {R : Subalgebra k A.K} {g : A.K} (hg : A.F.π R = spanIn R {g})
    {R' : Subalgebra k B.K} (hπ : B.F.π R' = spanIn R' {i g}) {T : Subalgebra k C.K} (hT : IsNormal T)
    (hDC : cubeChart (h.comp i) R A.F.π v' N' ≤ T) (hChartMapMem : ∀ y ∈ R', h y ∈ T) :
    cubeChart h R' B.F.π (fun b => v' (e (Sum.inr b))) (fun b => N' (e (Sum.inr b))) ≤ T := by
  refine NormalizedBlowupProperties.normalization_le L.base (adjoin_chartGenerators_le hChartMapMem ?_ ?_) hT
  · intro b
    exact hDC (adjoin_chartGenerators_le_cubeChart (v_mem_adjoin_chartGenerators (e (Sum.inr b))))
  · intro b f hf
    rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hπ] at hf
    have h1 := map_mem_spanIn_image (R' := T) hChartMapMem hf
    rw [Set.image_singleton, map_pow] at h1
    rw [div_eq_mul_inv]
    refine NormalizedBlowupProperties.mul_mem_of_mem_spanIn le_rfl ?_ h1
    rintro x rfl
    have hm : g ^ N' (e (Sum.inr b)) ∈ powIdeal A.F.π (N' (e (Sum.inr b))) R := by
      rw [powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hg]
      exact Submodule.subset_span rfl
    have hx := hDC (adjoin_chartGenerators_le_cubeChart (div_mem_adjoin_chartGenerators (i := h.comp i) (e (Sum.inr b)) hm))
    rw [← div_eq_mul_inv]
    simpa [map_pow] using hx

theorem map_mem_cubeChart_comp (L : CommutativeAlgebraHypotheses k) (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) (R : Subalgebra k A.K) :
    ∀ x ∈ cubeChart i R A.F.π v (fun a => N' (e (Sum.inl a))), h x ∈ cubeChart (h.comp i) R A.F.π v' N' := by
  intro x hx
  unfold cubeChart at *
  rw [mem_normalization, L.base.normal_val] at hx ⊢
  intro O hO hXO
  refine hx (O.comap h) (isValuationSubalgebra_comap hO) (adjoin_chartGenerators_le ?_ ?_ ?_)
  · intro y hy
    exact hXO (map_mem_adjoin_chartGenerators (i := h.comp i) hy)
  · intro a
    show h (v a) ∈ O
    rw [hv]
    exact hXO (v_mem_adjoin_chartGenerators _)
  · intro a f hf
    show h (i f / v a) ∈ O
    rw [map_div₀, hv]
    exact hXO (div_mem_adjoin_chartGenerators (i := h.comp i) (e (Sum.inl a)) hf)

theorem idealSheaf_eq_spanIn_map_of_isCube (L : CommutativeAlgebraHypotheses k) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a)))) {R : Subalgebra k A.K}
    (hR : R ∈ A.F.X) {g : A.K} (hg : A.F.π R = spanIn R {g}) {R' : Subalgebra k B.K} (hR'B : R' ∈ B.F.X)
    (hd' : Dominates R' (R.map i)) : B.F.π R' = spanIn R' {i g} := by
  rw [hb.π_eq R' hR'B, pullbackIdeal_eq_spanIn_image L.var A.F.var i hR (NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem L.base L.var B.F.var hR'B) hd', hg,
    spanIn_image_spanIn_singleton (map_mem_of_dominates hd')]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
