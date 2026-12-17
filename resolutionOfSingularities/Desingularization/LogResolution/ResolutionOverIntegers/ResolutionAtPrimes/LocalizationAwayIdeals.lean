import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem exists_mul_mem_of_algebraMap_mem_map (M : Submonoid A) [IsLocalization M B] (K : Ideal A) (a : A)
    (h : algebraMap A B a ∈ K.map (algebraMap A B)) : ∃ t ∈ M, t * a ∈ K := by
  obtain ⟨⟨k, m⟩, hk⟩ := (IsLocalization.mem_map_algebraMap_iff M B).1 h
  rw [← map_mul] at hk
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M B).1 hk
  refine ⟨c * m, mul_mem c.2 m.2, ?_⟩
  have e : (c : A) * m * a = c * k := by rw [← hc]; ring
  rw [e]
  exact K.mul_mem_left _ k.2

theorem exists_mul_mem_of_map_le (M : Submonoid A) [IsLocalization M B] (I K : Ideal A)
    (hI : I.FG) (h : I.map (algebraMap A B) ≤ K.map (algebraMap A B)) :
    ∃ t ∈ M, ∀ a ∈ I, t * a ∈ K := by
  classical
  obtain ⟨s, rfl⟩ := hI
  induction s using Finset.induction_on with
  | empty => exact ⟨1, M.one_mem, fun a ha => by simp at ha; simp [ha]⟩
  | insert b s hb ih =>
    obtain ⟨t₁, ht₁, h₁⟩ := ih (le_trans (Ideal.map_mono (Ideal.span_mono (by simp))) h)
    obtain ⟨t₂, ht₂, h₂⟩ := exists_mul_mem_of_algebraMap_mem_map M K b
      (h (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
    refine ⟨t₁ * t₂, mul_mem ht₁ ht₂, fun a ha => ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert, Submodule.mem_sup] at ha
    obtain ⟨x, hx, z, hz, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have e : t₁ * t₂ * (r * b + z) = (t₁ * r) * (t₂ * b) + t₂ * (t₁ * z) := by ring
    rw [e]
    exact K.add_mem (K.mul_mem_left _ h₂) (K.mul_mem_left _ (h₁ z hz))

theorem map_le_map_of_mul_mem {C : Type*} [CommRing C] [Algebra A C] (t : A)
    [IsLocalization.Away t C] (I K : Ideal A) (h : ∀ a ∈ I, t * a ∈ K) :
    I.map (algebraMap A C) ≤ K.map (algebraMap A C) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  have hu : IsUnit (algebraMap A C t) := IsLocalization.Away.algebraMap_isUnit t
  have e : algebraMap A C a = (hu.unit⁻¹ : Cˣ) * algebraMap A C (t * a) := by
    rw [map_mul, ← mul_assoc, hu.val_inv_mul, one_mul]
  rw [Ideal.mem_comap, e]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h a ha))

theorem exists_eq_unit_mul_algebraMap (M : Submonoid A) [IsLocalization M B] (z : B) :
    ∃ (a : A) (u : Bˣ), z = u * algebraMap A B a := by
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  have hu : IsUnit (algebraMap A B m) := IsLocalization.map_units B m
  refine ⟨a, hu.unit⁻¹, ?_⟩
  rw [← IsLocalization.mk'_spec B a m, mul_comm (IsLocalization.mk' B a m), ← mul_assoc,
    hu.val_inv_mul, one_mul]

theorem span_range_unit_mul {n : ℕ} (u : Fin n → Bˣ) (x : Fin n → B) :
    Ideal.span (Set.range fun i => (u i : B) * x i) = Ideal.span (Set.range x) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have e : x i = ((u i)⁻¹ : Bˣ) * ((u i : B) * x i) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier
