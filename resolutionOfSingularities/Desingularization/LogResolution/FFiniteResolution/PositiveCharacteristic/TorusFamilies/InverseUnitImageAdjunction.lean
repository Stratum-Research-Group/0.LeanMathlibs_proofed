import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RelativeSpanMonotonicity
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinInvUnitImages (i : K →ₐ[k] K') (D R₀ : Subalgebra k K) (E : Subalgebra k K') : Subalgebra k K' :=
  Algebra.adjoin k ((E : Set K') ∪ {x | ∃ t ∈ D, IsUnitIn R₀ t ∧ x = (i t)⁻¹})

theorem isUnitIn_one {R : Subalgebra k K} : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by simpa using one_mem R⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]
  exact mul_mem hx.2.2 hy.2.2

theorem le_adjoinInvUnitImages (i : K →ₐ[k] K') (D R₀ : Subalgebra k K) (E : Subalgebra k K') : E ≤ adjoinInvUnitImages i D R₀ E :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_map_mem_adjoinInvUnitImages (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} (E : Subalgebra k K') {t : K} (ht : t ∈ D)
    (hu : IsUnitIn R₀ t) : (i t)⁻¹ ∈ adjoinInvUnitImages i D R₀ E :=
  Algebra.subset_adjoin (Or.inr ⟨t, ht, hu, rfl⟩)

theorem exists_eq_div_of_mem_adjoinInvUnitImages (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E)
    {x : K'} (hx : x ∈ adjoinInvUnitImages i D R₀ E) : ∃ a ∈ E, ∃ t ∈ D, IsUnitIn R₀ t ∧ x = a / i t := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h | ⟨t, ht, hu, rfl⟩
    · exact ⟨x, h, 1, one_mem _, isUnitIn_one, by simp⟩
    · exact ⟨1, one_mem _, t, ht, hu, by simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k K' r, Subalgebra.algebraMap_mem _ r, 1, one_mem _, isUnitIn_one, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, t, ht, hu, rfl⟩ := hx
    obtain ⟨b, hb, s, hs, hv, rfl⟩ := hy
    have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
    have h2 : i s ≠ 0 := (map_ne_zero i).2 hv.2.1
    refine ⟨a * i s + b * i t, add_mem (mul_mem ha (hDE _ hs)) (mul_mem hb (hDE _ ht)), t * s,
      mul_mem ht hs, isUnitIn_mul hu hv, ?_⟩
    rw [map_mul]
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, t, ht, hu, rfl⟩ := hx
    obtain ⟨b, hb, s, hs, hv, rfl⟩ := hy
    have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
    have h2 : i s ≠ 0 := (map_ne_zero i).2 hv.2.1
    refine ⟨a * b, mul_mem ha hb, t * s, mul_mem ht hs, isUnitIn_mul hu hv, ?_⟩
    rw [map_mul]
    field_simp

theorem isLocalizationOf_adjoinInvUnitImages (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E) :
    IsLocalizationOf E (adjoinInvUnitImages i D R₀ E) := by
  refine ⟨le_adjoinInvUnitImages i D R₀ E, fun x hx => ?_⟩
  obtain ⟨a, ha, t, ht, hu, rfl⟩ := exists_eq_div_of_mem_adjoinInvUnitImages i hDE hx
  have h1 : i t ≠ 0 := (map_ne_zero i).2 hu.2.1
  exact ⟨a, ha, i t, hDE t ht, ⟨le_adjoinInvUnitImages i D R₀ E (hDE t ht), h1, inv_map_mem_adjoinInvUnitImages i E ht hu⟩, rfl⟩

theorem exists_isUnitIn_mul_mem_of_mem_spanIn (i : K →ₐ[k] K') {D R₀ : Subalgebra k K} {E : Subalgebra k K'} (hDE : ∀ d ∈ D, i d ∈ E)
    {Y : Set K'} (hY : spanIn E Y = Y) {x : K'} (hx : x ∈ spanIn (adjoinInvUnitImages i D R₀ E) Y) :
    ∃ t ∈ D, IsUnitIn R₀ t ∧ i t * x ∈ Y := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_mem _, isUnitIn_one, by simpa using hy⟩
  | zero => exact ⟨1, one_mem _, isUnitIn_one, by rw [mul_zero, ← hY]; exact zero_mem_spanIn⟩
  | add y z _ _ hy hz =>
    obtain ⟨t, ht, hu, hty⟩ := hy
    obtain ⟨s, hs, hv, hsz⟩ := hz
    refine ⟨t * s, mul_mem ht hs, isUnitIn_mul hu hv, ?_⟩
    rw [← hY]
    have e : i (t * s) * (y + z) = i s * (i t * y) + i t * (i s * z) := by
      rw [map_mul]; ring
    rw [e]
    refine add_mem_spanIn (mul_mem_spanIn (hDE _ hs) ?_) (mul_mem_spanIn (hDE _ ht) ?_)
    · rw [hY]; exact hty
    · rw [hY]; exact hsz
  | smul r y _ hy =>
    obtain ⟨t, ht, hu, hty⟩ := hy
    obtain ⟨a, ha, s, hs, hv, hr⟩ := exists_eq_div_of_mem_adjoinInvUnitImages i hDE r.2
    have h2 : i s ≠ 0 := (map_ne_zero i).2 hv.2.1
    refine ⟨s * t, mul_mem hs ht, isUnitIn_mul hv hu, ?_⟩
    rw [Subalgebra.smul_def, hr, map_mul, smul_eq_mul]
    have e : i s * i t * (a / i s * y) = a * (i t * y) := by field_simp
    rw [e, ← hY]
    exact mul_mem_spanIn ha (by rw [hY]; exact hty)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
