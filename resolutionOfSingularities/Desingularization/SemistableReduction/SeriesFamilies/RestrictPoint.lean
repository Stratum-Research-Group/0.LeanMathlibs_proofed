import Desingularization.SemistableReduction.SeriesFamilies.CubeRestrictionDefs
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeRestrictionOfPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') (S : Subalgebra k K') (x : K) :
    Desingularization.LogRegularModels.IsUnitIn (S.comap i) x ↔ Desingularization.LogRegularModels.IsUnitIn S (i x) := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

def restrictPoint (i : K →ₐ[k] K') (u : Desingularization.LogRegularModels.SeminormPoint k K') : Desingularization.LogRegularModels.SeminormPoint k K where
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
    show u.v (i x) = 0 ↔ ¬ Desingularization.LogRegularModels.IsUnitIn (u.R.comap i) x
    rw [u.supp _ ((Subalgebra.mem_comap _ _ _).1 hx), isUnitIn_comap_iff]

lemma hasCenter_restrictPoint_of_dominates_map (i : K →ₐ[k] K') (u : Desingularization.LogRegularModels.SeminormPoint k K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hu : u.HasCenter R') (hd : Desingularization.LogRegularModels.Dominates R' (R.map i)) : (restrictPoint i u).HasCenter R := by
  obtain ⟨hle, hv⟩ := hu
  obtain ⟨hmap, hnon⟩ := hd
  have hmem : ∀ f ∈ R, i f ∈ R' := fun f hf => hmap (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  refine ⟨fun f hf => (Subalgebra.mem_comap _ _ _).2 (hle (hmem f hf)), fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hv (i f) (hmem f hf)
  refine ⟨h1, ?_⟩
  show u.v (i f) < 1 ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R f
  rw [h2]
  constructor
  · intro hn hU
    refine hn ⟨hmem f hf, ?_, ?_⟩
    · rw [ne_eq, map_eq_zero]; exact hU.2.1
    · rw [← map_inv₀]; exact hmem _ hU.2.2
  · intro hn
    have hnu : i f ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := by
      refine ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun hU => hn ⟨hf, ?_, ?_⟩⟩
      · intro h0; exact hU.2.1 (by rw [h0, map_zero])
      · obtain ⟨g, hg, hgi⟩ := Subalgebra.mem_map.1 hU.2.2
        have hgi' : i g = i f⁻¹ := by rw [hgi, map_inv₀]
        have : g = f⁻¹ := RingHom.injective (i : K →+* K') hgi'
        rw [← this]; exact hg
    exact (hnon hnu).2

lemma map_mem_span_image_of_mem_span (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R')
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
    (T : Set K) : Desingularization.LogRegularModels.spanIn R' (i '' Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn R' (i '' T) := by
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact map_mem_span_image_of_mem_span i h T x hx
  · exact SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.image_mono Submodule.subset_span))

end Desingularization.SemistableReduction.BallFamilies.CubeRestrictionOfPoints
