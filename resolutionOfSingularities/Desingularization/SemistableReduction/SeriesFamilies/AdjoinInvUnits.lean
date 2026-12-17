import Desingularization.SemistableReduction.SeriesFamilies.SpanInSubalgebra
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinInvUnits (i : K →ₐ[k] K') (D R₀ : Subalgebra k K) (E : Subalgebra k K') : Subalgebra k K' :=
  Algebra.adjoin k ((E : Set K') ∪ {x | ∃ t ∈ D, Desingularization.LogRegularModels.IsUnitIn R₀ t ∧ x = (i t)⁻¹})

theorem isUnit_one {R : Subalgebra k K} : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by simpa using one_mem R⟩

theorem isUnit_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem le_adjoinInvUnits (i : K →ₐ[k] K') (D R₀ : Subalgebra k K) (E : Subalgebra k K') : E ≤ adjoinInvUnits i D R₀ E :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_map_mem_adjoinInvUnits (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} (E : Subalgebra k K') {t : K} (ht : t ∈ D)
    (hu : Desingularization.LogRegularModels.IsUnitIn R₀ t) : (i t)⁻¹ ∈ adjoinInvUnits i D R₀ E :=
  Algebra.subset_adjoin (Or.inr ⟨t, ht, hu, rfl⟩)

theorem exists_eq_div_of_mem_adjoinInvUnits (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E)
    {x : K'} (hx : x ∈ adjoinInvUnits i D R₀ E) : ∃ a ∈ E, ∃ t ∈ D, Desingularization.LogRegularModels.IsUnitIn R₀ t ∧ x = a / i t := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h | ⟨t, ht, hu, rfl⟩
    · exact ⟨x, h, 1, one_mem _, isUnit_one, by simp⟩
    · exact ⟨1, one_mem _, t, ht, hu, by simp⟩
  | algebraMap r => exact ⟨algebraMap k K' r, Subalgebra.algebraMap_mem _ r, 1, one_mem _, isUnit_one, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, t, ht, hu, rfl⟩ := hx
    obtain ⟨a', ha', t', ht', hu', rfl⟩ := hy
    have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
    have h2 : i t' ≠ 0 := (map_ne_zero i).2 hu'.2.1
    refine ⟨a * i t' + a' * i t, add_mem (mul_mem ha (hDE _ ht')) (mul_mem ha' (hDE _ ht)), t * t',
      mul_mem ht ht', isUnit_mul hu hu', ?_⟩
    rw [map_mul]; field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, t, ht, hu, rfl⟩ := hx
    obtain ⟨a', ha', t', ht', hu', rfl⟩ := hy
    have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
    have h2 : i t' ≠ 0 := (map_ne_zero i).2 hu'.2.1
    refine ⟨a * a', mul_mem ha ha', t * t', mul_mem ht ht', isUnit_mul hu hu', ?_⟩
    rw [map_mul]; field_simp

theorem isLocalizationOf_adjoinInvUnits (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E) :
    IsLocalizationOf E (adjoinInvUnits i D R₀ E) := by
  refine ⟨le_adjoinInvUnits i D R₀ E, fun x hx => ?_⟩
  obtain ⟨a, ha, t, ht, hu, rfl⟩ := exists_eq_div_of_mem_adjoinInvUnits i hDE hx
  have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
  exact ⟨a, ha, i t, hDE t ht, ⟨le_adjoinInvUnits i D R₀ E (hDE t ht), h1, inv_map_mem_adjoinInvUnits i E ht hu⟩, rfl⟩

theorem exists_unit_mul_mem_of_mem_spanIn_adjoinInvUnits (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E)
    {Y : Set K'} (hY : Desingularization.LogRegularModels.spanIn E Y = Y) {x : K'} (hx : x ∈ Desingularization.LogRegularModels.spanIn (adjoinInvUnits i D R₀ E) Y) :
    ∃ t ∈ D, Desingularization.LogRegularModels.IsUnitIn R₀ t ∧ i t * x ∈ Y := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_mem _, isUnit_one, by simpa using hy⟩
  | zero => exact ⟨1, one_mem _, isUnit_one, by rw [mul_zero, ← hY]; exact zero_mem_spanIn⟩
  | add y z _ _ hy hz =>
    obtain ⟨t, ht, hu, hty⟩ := hy
    obtain ⟨t', ht', hu', htz⟩ := hz
    refine ⟨t * t', mul_mem ht ht', isUnit_mul hu hu', ?_⟩
    rw [← hY]
    have e : i (t * t') * (y + z) = i t' * (i t * y) + i t * (i t' * z) := by rw [map_mul]; ring
    rw [e]
    refine add_mem_spanIn (mul_mem_spanIn (hDE _ ht') ?_) (mul_mem_spanIn (hDE _ ht) ?_)
    · rw [hY]; exact hty
    · rw [hY]; exact htz
  | smul r y _ hy =>
    obtain ⟨t, ht, hu, hty⟩ := hy
    obtain ⟨a, ha, t', ht', hu', hr⟩ := exists_eq_div_of_mem_adjoinInvUnits i hDE r.2
    have h2 : i t' ≠ 0 := (map_ne_zero i).2 hu'.2.1
    refine ⟨t' * t, mul_mem ht' ht, isUnit_mul hu' hu, ?_⟩
    rw [Subalgebra.smul_def, hr, map_mul, smul_eq_mul]
    have e : i t' * i t * (a / i t' * y) = a * (i t * y) := by field_simp
    rw [e, ← hY]
    exact mul_mem_spanIn ha (by rw [hY]; exact hty)

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
