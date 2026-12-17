import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') (S : Subalgebra k K') (x : K) :
    IsUnitIn (S.comap i) x ↔ IsUnitIn S (i x) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

def comap (i : K →ₐ[k] K') (u : GlobalPresentations.SeminormPoint k K') : GlobalPresentations.SeminormPoint k K where
  R := u.R.comap i
  v f := u.v (i f)
  junk x hx := u.junk _ (fun h => hx ((Subalgebra.mem_comap _ _ _).2 h))
  nonneg x := u.nonneg _
  one := by show u.v (i 1) = 1; rw [map_one]; exact u.one
  mul x hx y hy := by
    show u.v (i (x * y)) = u.v (i x) * u.v (i y)
    rw [map_mul]; exact u.mul _ ((Subalgebra.mem_comap _ _ _).1 hx) _ ((Subalgebra.mem_comap _ _ _).1 hy)
  add x hx y hy := by
    show u.v (i (x + y)) ≤ max (u.v (i x)) (u.v (i y))
    rw [map_add]; exact u.add _ ((Subalgebra.mem_comap _ _ _).1 hx) _ ((Subalgebra.mem_comap _ _ _).1 hy)
  triv c := by show u.v (i (algebraMap k K c)) ≤ 1; rw [AlgHom.commutes]; exact u.triv c
  supp x hx := by
    show u.v (i x) = 0 ↔ ¬ IsUnitIn (u.R.comap i) x
    rw [u.supp _ ((Subalgebra.mem_comap _ _ _).1 hx), isUnitIn_comap_iff]

lemma comap_hasCenter (i : K →ₐ[k] K') (u : GlobalPresentations.SeminormPoint k K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hu : u.HasCenterOn R') (hd : Dominates R' (R.map i)) : (comap i u).HasCenterOn R := by
  obtain ⟨hle, hv⟩ := hu
  obtain ⟨hmap, hnon⟩ := hd
  have hmem : ∀ f ∈ R, i f ∈ R' := fun f hf => hmap (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  refine ⟨fun f hf => (Subalgebra.mem_comap _ _ _).2 (hle (hmem f hf)), fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hv (i f) (hmem f hf)
  refine ⟨h1, ?_⟩
  show u.v (i f) < 1 ↔ ¬ IsUnitIn R f
  rw [h2]
  constructor
  · intro hn hU
    refine hn ⟨hmem f hf, ?_, ?_⟩
    · rw [ne_eq, map_eq_zero]; exact hU.2.1
    · rw [← map_inv₀]; exact hmem _ hU.2.2
  · intro hn
    have hnu : i f ∈ nonUnitsIn (R.map i) := by
      refine ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun hU => hn ⟨hf, ?_, ?_⟩⟩
      · intro h0; exact hU.2.1 (by rw [h0, map_zero])
      · obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.1 hU.2.2
        have hgi' : i g = i f⁻¹ := by rw [hgi, map_inv₀]
        have : g = f⁻¹ := RingHom.injective (i : K →+* K') hgi'
        rw [← this]; exact hg
    exact (hnon hnu).2

lemma apply_mem_span_image (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R')
    (T : Set K) (x : K) (hx : x ∈ Submodule.span R T) : i x ∈ Submodule.span R' (i '' T) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    have hr : i r ∈ R' := h (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
    have : i (r • x) = (⟨i r, hr⟩ : R') • i x := by
      change i ((r : K) * x) = i r * i x
      rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R')
    (T : Set K) : spanIn R' (i '' spanIn R T) = spanIn R' (i '' T) := by
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_span_image i h T x hx
  · exact SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.image_mono Submodule.subset_span))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointRestriction
