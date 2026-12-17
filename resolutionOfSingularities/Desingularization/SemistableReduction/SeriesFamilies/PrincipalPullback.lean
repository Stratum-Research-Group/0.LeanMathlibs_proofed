import Desingularization.SemistableReduction.SeriesFamilies.MuGradingWall
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
namespace Desingularization.SemistableReduction.BallFamilies.PrincipalPullback
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton_iff {R : Subalgebra k K} {x y : K} : x ∈ Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma isU_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isU_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Desingularization.LogRegularModels.spanIn R {x} = Desingularization.LogRegularModels.spanIn R {y}) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn R {y} := by rw [← h]; exact Submodule.subset_span rfl
  have h2 : y ∈ Desingularization.LogRegularModels.spanIn R {x} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, he⟩ := mem_spanIn_singleton_iff.mp h1
  obtain ⟨s, hs, he'⟩ := mem_spanIn_singleton_iff.mp h2
  refine ⟨?_, div_ne_zero hx hy, ?_⟩
  · have : x / y = r := by rw [he, mul_div_cancel_right₀ r hy]
    rw [this]
    exact hr
  · have : (x / y)⁻¹ = s := by rw [inv_div, he', mul_div_cancel_right₀ s hx]
    rw [this]
    exact hs

lemma spanIn_eq_spanIn_singleton_of_mem {R : Subalgebra k K} {S : Set K} {f : K} (hf : f ∈ S)
    (h : ∀ x ∈ S, x ∈ Desingularization.LogRegularModels.spanIn R {f}) : Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {f} := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.mpr h
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hf))

lemma inj (i : K →ₐ[k] K') : Function.Injective i := i.toRingHom.injective

lemma mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← inj i he]
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) ↔ Desingularization.LogRegularModels.IsUnitIn R x := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [← map_inv₀, mem_map_iff, mem_map_iff, map_ne_zero]

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x ↔ Desingularization.LogRegularModels.IsUnitIn R' (i x) := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) : Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => id (h.1 ((mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ Desingularization.LogRegularModels.nonUnits R' := h.2 ⟨(mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mp h')⟩

lemma dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Desingularization.LogRegularModels.Dominates (R'.comap i) R) : Desingularization.LogRegularModels.Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact id (h.1 hx)
  · rintro y ⟨hy, hu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    have : x ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i) := h.2 ⟨hx, fun h' => hu ((isUnitIn_map_iff i).mpr h')⟩
    exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mpr h')⟩

lemma pull_comap_eq_spanIn_singleton (i : K →ₐ[k] K') (X : Desingularization.LogRegularModels.Model k K) (a : Desingularization.LogRegularModels.IdealSheaf k K) (R' : Subalgebra k K') (f : K)
    (hf : f ≠ 0) (hmem : ∃ R ∈ X, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ f ∈ a R)
    (hspan : pullAlong i X a R' = Desingularization.LogRegularModels.spanIn R' {i f}) :
    Desingularization.LogRegularModels.pullback X a (R'.comap i) = Desingularization.LogRegularModels.spanIn (R'.comap i) {f} := by
  unfold Desingularization.LogRegularModels.pullback
  obtain ⟨R, hR, hd, hfa⟩ := hmem
  refine spanIn_eq_spanIn_singleton_of_mem (f := f) ?_ ?_
  · exact ⟨R, hR, dominates_comap_of_dominates_map i hd, hfa⟩
  rintro h ⟨R1, hR1, hd1, hh⟩
  have hm : i h ∈ Desingularization.LogRegularModels.spanIn R' {i f} := by
    rw [← hspan]
    exact Submodule.subset_span ⟨R1, hR1, dominates_map_of_dominates_comap i hd1, h, hh, rfl⟩
  obtain ⟨r, hr, he⟩ := mem_spanIn_singleton_iff.mp hm
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf
  rw [mem_spanIn_singleton_iff]
  refine ⟨h / f, ?_, (div_mul_cancel₀ h hf).symm⟩
  rw [Subalgebra.mem_comap, map_div₀, he, mul_div_cancel_right₀ r hif]
  exact hr

lemma exists_generator_of_pullAlong_eq_spanIn_singleton {k : Type u} [Field k] (hB : SubalgebraSpectrumProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {i : K →ₐ[k] K'} {X : Desingularization.LogRegularModels.Model k K} {a : Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K'} {f' : K'}
    (hl : IsLocalSubalgebra R') (hf' : f' ≠ 0) (h : pullAlong i X a R' = Desingularization.LogRegularModels.spanIn R' {f'}) :
    ∃ f : K, f ≠ 0 ∧ (∃ R ∈ X, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ f ∈ a R) ∧
      pullAlong i X a R' = Desingularization.LogRegularModels.spanIn R' {i f} ∧ Desingularization.LogRegularModels.IsUnitIn R' (i f / f') := by
  unfold pullAlong at h ⊢
  obtain ⟨t, ⟨R, hR, hd, f, hfa, rfl⟩, ht0, hts⟩ := hB.gen_of_princ hl hf' h
  have hf0 : f ≠ 0 := fun h0 => ht0 (by rw [h0, map_zero])
  exact ⟨f, hf0, ⟨R, hR, hd, hfa⟩, hts, isUnitIn_div_of_spanIn_eq ht0 hf' (hts.symm.trans h)⟩

end Desingularization.SemistableReduction.BallFamilies.PrincipalPullback
