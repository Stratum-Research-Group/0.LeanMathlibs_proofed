import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallDescentConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PullbacksAlongComap
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_span_singleton {R : Subalgebra vk.integer K} {x y : K} : x ∈ span R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div_of_span_eq {R : Subalgebra vk.integer K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : span R {x} = span R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ span R {y} := by rw [← h]; exact Submodule.subset_span rfl
  have h2 : y ∈ span R {x} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, he⟩ := mem_span_singleton.mp h1
  obtain ⟨s, hs, he'⟩ := mem_span_singleton.mp h2
  refine ⟨?_, div_ne_zero hx hy, ?_⟩
  · have : x / y = r := by rw [he, mul_div_cancel_right₀ r hy]
    rw [this]; exact hr
  · have : (x / y)⁻¹ = s := by rw [inv_div, he', mul_div_cancel_right₀ s hx]
    rw [this]; exact hs

lemma span_eq_span_singleton_of_mem {R : Subalgebra vk.integer K} {S : Set K} {f : K} (hf : f ∈ S)
    (h : ∀ x ∈ S, x ∈ span R {f}) : span R S = span R {f} := by
  unfold span
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.mpr h
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hf))

lemma inj (i : K →ₐ[k] K') : Function.Injective i := i.toRingHom.injective

lemma apply_mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} : i x ∈ R.map (i.restrictScalars vk.integer) ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩; rwa [← inj i he]
  · intro hx; exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn; rw [← map_inv₀, apply_mem_map_iff, apply_mem_map_iff, map_ne_zero]

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {x : K} : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) x ↔ IsUnitIn R' (i x) := by
  unfold IsUnitIn; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero, AlgHom.coe_restrictScalars']

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (h : Dominates R' (R.map (i.restrictScalars vk.integer))) : Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => id (h.1 ((apply_mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ nonunitsIn R' := h.2 ⟨(apply_mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mp h')⟩

lemma dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (h : Dominates (R'.comap (i.restrictScalars vk.integer)) R) : Dominates R' (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact id (h.1 hx)
  · rintro y ⟨hy, hu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    have : x ∈ nonunitsIn (R'.comap (i.restrictScalars vk.integer)) := h.2 ⟨hx, fun h' => hu ((isUnitIn_map_iff i).mpr h')⟩
    exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mpr h')⟩

lemma pullback_comap_eq_span_singleton (i : K →ₐ[k] K') (X : ModelSpace vk K) (a : IdealSheaf vk K) (R' : Subalgebra vk.integer K') (f : K)
    (hf : f ≠ 0) (hmem : ∃ R ∈ X, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ f ∈ a R)
    (hspan : pullbackIdeal i X a R' = span R' {i f}) :
    pullback X a (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) {f} := by
  unfold pullback
  obtain ⟨R, hR, hd, hfa⟩ := hmem
  refine span_eq_span_singleton_of_mem (f := f) ?_ ?_
  · exact ⟨R, hR, dominates_comap_of_dominates_map i hd, hfa⟩
  rintro h ⟨R1, hR1, hd1, hh⟩
  have hm : i h ∈ span R' {i f} := by
    rw [← hspan]; exact Submodule.subset_span ⟨R1, hR1, dominates_map_of_dominates_comap i hd1, h, hh, rfl⟩
  obtain ⟨r, hr, he⟩ := mem_span_singleton.mp hm
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf
  rw [mem_span_singleton]
  refine ⟨h / f, ?_, (div_mul_cancel₀ h hf).symm⟩
  rw [Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_div₀, he, mul_div_cancel_right₀ r hif]
  exact hr

lemma exists_pullbackIdeal_eq_span_singleton_image {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {i : K →ₐ[k] K'} {X : ModelSpace vk K} {a : IdealSheaf vk K} {R' : Subalgebra vk.integer K'} {f' : K'}
    (hl : IsLocalSubalgebra R') (hf' : f' ≠ 0) (h : pullbackIdeal i X a R' = span R' {f'}) :
    ∃ f : K, f ≠ 0 ∧ (∃ R ∈ X, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ f ∈ a R) ∧
      pullbackIdeal i X a R' = span R' {i f} ∧ IsUnitIn R' (i f / f') := by
  unfold pullbackIdeal at h ⊢
  obtain ⟨t, ⟨R, hR, hd, f, hfa, rfl⟩, ht0, hts⟩ := hB.gen_of_princ hl hf' h
  have hf0 : f ≠ 0 := fun h0 => ht0 (by rw [h0, map_zero])
  exact ⟨f, hf0, ⟨R, hR, hd, hfa⟩, hts, isUnitIn_div_of_span_eq ht0 hf' (hts.symm.trans h)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PullbacksAlongComap
