import Mathlib

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitMulProduct

theorem exists_eq_unit_mul_prod_of_dvd_multiset_prod {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M] {ι : Type*} (x : ι → M)
    (hx : ∀ i, Prime (x i)) (s : Multiset ι) :
    ∀ δ : M, δ ∣ (s.map x).prod → ∃ (u : Mˣ) (t : Multiset ι), t ≤ s ∧ δ = u * (t.map x).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro δ h
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    exact ⟨(isUnit_of_dvd_one h).unit, 0, le_refl _, by simp⟩
  | cons j s ih =>
    intro δ h
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    obtain ⟨c, hc⟩ := h
    have hj : x j ∣ δ * c := ⟨(s.map x).prod, hc.symm⟩
    rcases (hx j).dvd_or_dvd hj with ⟨δ', rfl⟩ | ⟨c', rfl⟩
    · have h' : δ' ∣ (s.map x).prod := ⟨c, by
        have h2 : x j * (s.map x).prod = x j * (δ' * c) := hc.trans (mul_assoc _ _ _)
        exact mul_left_cancel₀ (hx j).ne_zero h2⟩
      obtain ⟨u, t, ht, he⟩ := ih δ' h'
      refine ⟨u, j ::ₘ t, Multiset.cons_le_cons j ht, ?_⟩
      rw [he, Multiset.map_cons, Multiset.prod_cons]
      exact mul_left_comm _ _ _
    · have h' : δ ∣ (s.map x).prod := ⟨c', by
        have h2 : x j * (s.map x).prod = x j * (δ * c') := hc.trans (mul_left_comm _ _ _)
        exact mul_left_cancel₀ (hx j).ne_zero h2⟩
      obtain ⟨u, t, ht, he⟩ := ih δ h'
      exact ⟨u, t, ht.trans (Multiset.le_cons_self s j), he⟩

theorem exists_eq_unit_mul_prod_pow_of_dvd_prod_pow {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M] {r : ℕ} (x : Fin r → M)
    (hx : ∀ i, Prime (x i)) (δ : M) (n : ℕ) (h : δ ∣ (∏ i, x i) ^ n) :
    ∃ (u : Mˣ) (a : Fin r → ℕ), δ = u * ∏ i, x i ^ a i := by
  have hs : (∏ i, x i) ^ n = ((n • (Finset.univ : Finset (Fin r)).val).map x).prod := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]; rfl
  rw [hs] at h
  obtain ⟨u, t, -, he⟩ := exists_eq_unit_mul_prod_of_dvd_multiset_prod x hx _ δ h
  refine ⟨u, fun i => t.count i, ?_⟩
  rw [he, Finset.prod_multiset_map_count]
  congr 1
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hi
  rw [hi, pow_zero]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitMulProduct
