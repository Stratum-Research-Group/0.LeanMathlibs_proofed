import Mathlib
namespace Desingularization.FunctorialResolution.LocalizationSpreading.UniformMultipliers
open scoped nonZeroDivisors

section

theorem _root_.Desingularization.FunctorialResolution.LocalizationSpreading.exists_uniform_mul_mem {R : Type*} [CommRing R] [IsNoetherianRing R] (M : Submonoid R) (J N : Ideal R)
    (h : ∀ a ∈ J, ∃ m ∈ M, m * a ∈ N) : ∃ m ∈ M, ∀ a ∈ J, m * a ∈ N := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  choose! mf hmM hmN using h
  refine ⟨∏ a ∈ S, mf a, prod_mem fun a ha => hmM a (hS ▸ Ideal.subset_span ha), ?_⟩
  have hle : J ≤ Submodule.comap (LinearMap.mulLeft R (∏ a ∈ S, mf a)) N := by
    rw [← hS, Ideal.span_le]
    intro a ha
    change (∏ a ∈ S, mf a) * a ∈ N
    rw [← Finset.mul_prod_erase S mf ha, mul_comm (mf a), mul_assoc]
    exact N.mul_mem_left _ (hmN a (hS ▸ Ideal.subset_span ha))
  intro a ha
  exact hle ha

theorem _root_.Desingularization.FunctorialResolution.LocalizationSpreading.exists_away_span_singleton_of_localization {R : Type*} [CommRing R] [IsNoetherianRing R] (M : Submonoid R) (L : Type*) [CommRing L]
    [Algebra R L] [IsLocalization M L] (J : Ideal R) (g : L) (hg : g ∈ L⁰)
    (hJ : J.map (algebraMap R L) = Ideal.span {g}) :
    ∃ s ∈ M, ∃ j : R, ∀ (Rs : Type*) [CommRing Rs] [Algebra R Rs] [IsLocalization.Away s Rs],
      J.map (algebraMap R Rs) = Ideal.span {algebraMap R Rs j} ∧ algebraMap R Rs j ∈ Rs⁰ := by
  have hgJ : g ∈ J.map (algebraMap R L) := hJ ▸ Ideal.subset_span rfl
  obtain ⟨⟨⟨j, hj⟩, t⟩, hjt⟩ := (IsLocalization.mem_map_algebraMap_iff M L).mp hgJ
  simp only at hjt
  have htu : IsUnit (algebraMap R L t) := IsLocalization.map_units L t
  have hj0 : algebraMap R L j ∈ L⁰ := by
    rw [← hjt]; exact mul_mem hg (htu.mem_nonZeroDivisors)
  have hJ' : J.map (algebraMap R L) = Ideal.span {algebraMap R L j} := by
    rw [hJ, ← hjt, Ideal.span_singleton_mul_right_unit htu]
  have h1 : ∀ a ∈ J, ∃ m ∈ M, m * a ∈ Ideal.span {j} := by
    intro a ha
    have : algebraMap R L a ∈ Ideal.span {algebraMap R L j} := hJ' ▸ Ideal.mem_map_of_mem _ ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
    obtain ⟨⟨b, u⟩, rfl⟩ := IsLocalization.mk'_surjective M c
    have e : algebraMap R L (b * j) = algebraMap R L (u * a) := by
      rw [map_mul, map_mul, ← hc, ← mul_assoc, mul_comm (algebraMap R L (u : R)), IsLocalization.mk'_spec]
    obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists M L).mp e
    refine ⟨v * u, mul_mem v.2 u.2, ?_⟩
    rw [mul_assoc, ← hv]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self j))
  let K : Ideal R := Submodule.comap (LinearMap.mulLeft R j) ⊥
  have hK : ∀ k, k ∈ K ↔ j * k = 0 := fun k => by
    change (LinearMap.mulLeft R j) k ∈ (⊥ : Ideal R) ↔ _
    simp
  have h2 : ∀ a ∈ K, ∃ m ∈ M, m * a ∈ (⊥ : Ideal R) := by
    intro a ha
    have e : algebraMap R L j * algebraMap R L a = 0 := by rw [← map_mul, (hK a).mp ha, map_zero]
    have : algebraMap R L a = 0 := (mem_nonZeroDivisors_iff_right.mp hj0) _ (by rw [mul_comm]; exact e)
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M L a).mp this
    exact ⟨m, m.2, by simpa using hm⟩
  obtain ⟨s1, hs1M, hs1⟩ := _root_.Desingularization.FunctorialResolution.LocalizationSpreading.exists_uniform_mul_mem M J _ h1
  obtain ⟨s2, hs2M, hs2⟩ := _root_.Desingularization.FunctorialResolution.LocalizationSpreading.exists_uniform_mul_mem M K _ h2
  refine ⟨s1 * s2, mul_mem hs1M hs2M, j, fun Rs _ _ _ => ?_⟩
  have hsu : IsUnit (algebraMap R Rs (s1 * s2)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hsu
  have hs1u : IsUnit (algebraMap R Rs s1) := isUnit_of_mul_isUnit_left hsu
  have hs2u : IsUnit (algebraMap R Rs s2) := isUnit_of_mul_isUnit_right hsu
  constructor
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hs1 a ha)
      rw [Ideal.mem_comap]
      have e : algebraMap R Rs s1 * algebraMap R Rs a = algebraMap R Rs r * algebraMap R Rs j := by
        rw [← map_mul, ← map_mul, hr]
      have : algebraMap R Rs a = (hs1u.unit⁻¹ : Rsˣ) * (algebraMap R Rs r * algebraMap R Rs j) := by
        rw [← e, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [this, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hj
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (s1 * s2)) x
    have e : algebraMap R Rs (r * j) = 0 := by
      rw [map_mul, ← IsLocalization.mk'_spec Rs r m, mul_right_comm, hx, zero_mul]
    obtain ⟨m', hm'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (s1 * s2)) Rs _).mp e
    obtain ⟨k, hk⟩ := m'.2
    have hkK : (s1 * s2) ^ k * r ∈ K := by
      rw [hK]
      have hk' : (s1 * s2) ^ k = (m' : R) := hk
      rw [hk', ← hm']; ring
    have h3 : s2 * ((s1 * s2) ^ k * r) = 0 := by simpa using hs2 _ hkK
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨(s1 * s2) ^ (k + 1), k + 1, rfl⟩, ?_⟩
    change (s1 * s2) ^ (k + 1) * r = 0
    calc (s1 * s2) ^ (k + 1) * r = s1 * (s2 * ((s1 * s2) ^ k * r)) := by ring
      _ = 0 := by rw [h3, mul_zero]

end

end Desingularization.FunctorialResolution.LocalizationSpreading.UniformMultipliers
