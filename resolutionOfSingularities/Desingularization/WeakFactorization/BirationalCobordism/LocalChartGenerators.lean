import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

theorem subalgebraSpectrum_properties : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
theorem grading_properties : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k
    subalgebraSpectrum_properties
theorem variety_properties : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k
    subalgebraSpectrum_properties grading_properties

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isLocal_of_mem_spec {A R : Subalgebra k L} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  exact ((subalgebraSpectrum_properties (k := k)).spec_iff.mp h).1

theorem le_of_mem_spec {A R : Subalgebra k L} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  exact ((subalgebraSpectrum_properties (k := k)).spec_iff.mp h).2.1

theorem isUnitIn_left_of_mul {R : Subalgebra k L} {x y : L} (hx : x ∈ R) (hy : y ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨-, hxy0, hinv⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
  refine ⟨hx, hx0, ?_⟩
  have hmem : y * (x * y)⁻¹ ∈ R := R.mul_mem hy hinv
  have heq : y * (x * y)⁻¹ = x⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rwa [heq] at hmem

theorem isUnitIn_mul {R : Subalgebra k L} {x y : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  refine ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hx.2.2 hy.2.2

theorem exists_isUnitIn_of_sum {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {ι : Type*} (s : Finset ι) (x : ι → L)
    (hx : ∀ i ∈ s, x i ∈ R) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (∑ i ∈ s, x i)) : ∃ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (x i) := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hall : ∀ i ∈ s, x i ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
    fun i hi => ⟨hx i hi, hne i hi⟩
  have hsum := Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties.sum_mem_nonUnits
    (subalgebraSpectrum_properties (k := k)) hR s x hall
  exact hsum.2 hu

theorem exists_isUnitIn_of_one_add_sum_eq_zero {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {ι : Type*} (s : Finset ι) (x : ι → L)
    (hx : ∀ i ∈ s, x i ∈ R) (hu : 1 + ∑ i ∈ s, x i = 0) : ∃ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (x i) := by
  have hs : ∑ i ∈ s, x i = -1 := by linear_combination hu
  refine exists_isUnitIn_of_sum hR s x hx ?_
  rw [hs]
  refine ⟨R.neg_mem R.one_mem, by norm_num, ?_⟩
  rw [inv_neg, inv_one]
  exact R.neg_mem R.one_mem

theorem mem_span_singleton_iff_exists {R : Subalgebra k L} {x γ : L} :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R {γ} ↔ ∃ r ∈ R, x = r * γ := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem span_singleton_eq_of_isUnitIn_mul {R : Subalgebra k L} {γ x r : L} (hr : _root_.Desingularization.LogRegularModels.IsUnitIn R r) (hx : x = r * γ) :
    _root_.Desingularization.LogRegularModels.spanIn R {γ} = _root_.Desingularization.LogRegularModels.spanIn R {x} := by
  obtain ⟨hrR, hr0, hrinv⟩ := hr
  ext y
  rw [mem_span_singleton_iff_exists, mem_span_singleton_iff_exists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s * r⁻¹, R.mul_mem hs hrinv, ?_⟩
    rw [hx]
    field_simp
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s * r, R.mul_mem hs hrR, ?_⟩
    rw [hx]
    ring

theorem exists_isUnitIn_factor_eq_mul_generator {R : Subalgebra k L} {γ : L} (hγ : γ ≠ 0) {d : ℕ} (x : Fin d → L)
    (hx : ∀ l, x l ∈ _root_.Desingularization.LogRegularModels.spanIn R {γ}) (hp : γ ^ d ∈ _root_.Desingularization.LogRegularModels.spanIn R {∏ l, x l}) (l0 : Fin d) :
    ∃ r, _root_.Desingularization.LogRegularModels.IsUnitIn R r ∧ x l0 = r * γ := by
  choose r hr hxr using fun l => (mem_span_singleton_iff_exists (R := R)).mp (hx l)
  obtain ⟨s, hs, hγs⟩ := (mem_span_singleton_iff_exists (R := R)).mp hp
  have hprod : ∏ l, x l = (∏ l, r l) * γ ^ d := by
    simp_rw [hxr]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hγd : γ ^ d ≠ 0 := pow_ne_zero d hγ
  have hsP : s * ∏ l, r l = 1 := by
    have h1 : (s * ∏ l, r l) * γ ^ d = 1 * γ ^ d := by
      rw [one_mul, mul_assoc, ← hprod, ← hγs]
    exact mul_right_cancel₀ hγd h1
  have hPmem : (∏ l, r l) ∈ R := R.prod_mem fun l _ => hr l
  have hPunit : _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ l, r l) := by
    refine ⟨hPmem, right_ne_zero_of_mul_eq_one hsP, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left hsP]
    exact hs
  refine ⟨r l0, ?_, hxr l0⟩
  refine isUnitIn_left_of_mul (hr l0) (R.prod_mem (t := Finset.univ.erase l0) fun l _ => hr l) ?_
  rw [Finset.mul_prod_erase Finset.univ r (Finset.mem_univ l0)]
  exact hPunit

private theorem isUnitIn_comap_iff (i : K →ₐ[k] L) {R : Subalgebra k L} {x : K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn (R.comap i) x ↔
      _root_.Desingularization.LogRegularModels.IsUnitIn R (i x) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

private theorem isUnitIn_map_iff (i : K →ₐ[k] L) {R0 : Subalgebra k K} {x : K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn (R0.map i) (i x) ↔
      _root_.Desingularization.LogRegularModels.IsUnitIn R0 x := by
  have hinj : Function.Injective i := i.toRingHom.injective
  have hmem : ∀ y : K, i y ∈ R0.map i ↔ y ∈ R0 := fun y => by
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨z, hz, hzy⟩
      rwa [← hinj hzy]
    · intro hy
      exact ⟨y, hy, rfl⟩
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  rw [hmem, ← map_inv₀, hmem, map_ne_zero]

theorem isLocal_comap (i : K →ₐ[k] L) {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (R.comap i) := by
  intro x hx
  rw [Subalgebra.mem_comap] at hx
  rcases hR (i x) hx with h | h
  · exact Or.inl ((isUnitIn_comap_iff i).mpr h)
  · refine Or.inr ((isUnitIn_comap_iff i).mpr ?_)
    rwa [map_sub, map_one]

theorem dominates_comap_of_liesOver (i : K →ₐ[k] L) {R : Subalgebra k L} {R0 : Subalgebra k K} (h : LiesOver i R R0) :
    _root_.Desingularization.LogRegularModels.Dominates (R.comap i) R0 := by
  obtain ⟨hle, hnu⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [Subalgebra.mem_comap]
    exact hle (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)
  · obtain ⟨hxR0, hxnu⟩ := hx
    have hmap : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits (R0.map i) :=
      ⟨Subalgebra.mem_map.mpr ⟨x, hxR0, rfl⟩, fun hu => hxnu ((isUnitIn_map_iff i).mp hu)⟩
    obtain ⟨hiR, hinu⟩ := hnu hmap
    exact ⟨hiR, fun hu => hinu ((isUnitIn_comap_iff i).mp hu)⟩

theorem liesOver_unique (i : K →ₐ[k] L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R0 R0' : Subalgebra k K} (h0 : R0 ∈ Y)
    (h0' : R0' ∈ Y) {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (ho : LiesOver i R R0) (ho' : LiesOver i R R0') :
    R0 = R0' := by
  exact (variety_properties (k := k)).dom_eq hY h0 h0' (isLocal_comap i hR)
    (dominates_comap_of_liesOver i ho) (dominates_comap_of_liesOver i ho')

theorem map_mem_of_liesOver (i : K →ₐ[k] L) {R : Subalgebra k L} {R0 : Subalgebra k K} (h : LiesOver i R R0) {x : K}
    (hx : x ∈ R0) : i x ∈ R := by
  exact h.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)

theorem isUnitIn_of_liesOver (i : K →ₐ[k] L) {R : Subalgebra k L} {R0 : Subalgebra k K} (h : LiesOver i R R0) {x : K}
    (hx : x ∈ R0) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (i x)) : _root_.Desingularization.LogRegularModels.IsUnitIn R0 x := by
  by_contra hnot
  have hmap : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits (R0.map i) :=
    ⟨Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩, fun hu' => hnot ((isUnitIn_map_iff i).mp hu')⟩
  exact (h.2 hmap).2 hu

end

end Desingularization.WeakFactorization.BirationalCobordism
