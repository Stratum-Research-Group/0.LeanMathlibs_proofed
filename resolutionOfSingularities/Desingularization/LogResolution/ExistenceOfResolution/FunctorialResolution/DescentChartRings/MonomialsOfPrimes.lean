import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.MonomialsOfPrimes
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.exists_le_associated_of_dvd_prod_primes {R ι : Type*} [CommMonoidWithZero R] [IsCancelMulZero R] (z : ι → R)
    (M : Multiset ι) (hz : ∀ i ∈ M, Prime (z i)) : ∀ t : R, t ∣ (M.map z).prod → ∃ M' ≤ M, Associated t (M'.map z).prod := by
  induction M using Multiset.induction_on with
  | empty =>
    intro t ht
    refine ⟨0, le_rfl, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero] at ht ⊢
    exact associated_one_iff_isUnit.2 (isUnit_of_dvd_one ht)
  | cons i M ih =>
    have hzi : Prime (z i) := hz i (Multiset.mem_cons_self i M)
    have ih := ih (fun j hj => hz j (Multiset.mem_cons_of_mem hj))
    intro t ht
    rw [Multiset.map_cons, Multiset.prod_cons] at ht
    by_cases h : z i ∣ t
    · obtain ⟨t', rfl⟩ := h
      have ht' : t' ∣ (M.map z).prod := (mul_dvd_mul_iff_left hzi.ne_zero).1 ht
      obtain ⟨M', hM', hA⟩ := ih t' ht'
      refine ⟨i ::ₘ M', Multiset.cons_le_cons i hM', ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact hA.mul_left (z i)
    · obtain ⟨c, hc⟩ := ht
      have hzc : z i ∣ t * c := ⟨(M.map z).prod, hc.symm⟩
      obtain ⟨c', rfl⟩ := (hzi.dvd_or_dvd hzc).resolve_left h
      have hP : (M.map z).prod = t * c' := by
        apply mul_left_cancel₀ hzi.ne_zero
        rw [hc, mul_left_comm]
      obtain ⟨M', hM', hA⟩ := ih t ⟨c', hP⟩
      exact ⟨M', hM'.trans (Multiset.le_cons_self M i), hA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.exists_monomial_of_radical_primes {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} (z : Fin m → R)
    (S : Finset (Fin m)) (hz : ∀ i ∈ S, Prime (z i)) (t : R)
    (hrad : ∀ P : Ideal R, P.IsPrime → t ∈ P → ∃ i ∈ S, z i ∈ P) :
    ∃ (a : Fin m → ℕ) (v : Rˣ), t = v * ∏ i, z i ^ a i ∧ ∀ i ∉ S, a i = 0 := by
  classical
  have hu : ∏ i ∈ S, z i ∈ (Ideal.span {t}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hle, hP⟩
    obtain ⟨i, hi, hzi⟩ := hrad P hP (hle (Ideal.mem_span_singleton_self t))
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem z hi
    rw [hc]
    exact Ideal.mul_mem_right _ _ hzi
  obtain ⟨N, hN⟩ := hu
  have hdvd : t ∣ ((N • S.val).map z).prod := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]
    exact Ideal.mem_span_singleton.1 hN
  obtain ⟨M', hM', ⟨v, hv⟩⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.exists_le_associated_of_dvd_prod_primes z (N • S.val)
    (fun i hi => hz i (by simpa using Multiset.mem_of_mem_nsmul hi)) t hdvd
  refine ⟨fun i => M'.count i, v⁻¹, ?_, ?_⟩
  · have hprod : (M'.map z).prod = ∏ i, z i ^ M'.count i := by
      rw [Finset.prod_multiset_map_count]
      refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hi
      rw [hi, pow_zero]
    show t = ↑v⁻¹ * ∏ i, z i ^ Multiset.count i M'
    rw [← hprod, ← hv, mul_comm, mul_assoc, Units.mul_inv, mul_one]
  · intro i hi
    have h1 := Multiset.count_le_of_le i hM'
    have h0 : S.val.count i = 0 := Multiset.count_eq_zero.2 (show i ∉ S.val from hi)
    rw [Multiset.count_nsmul, h0, mul_zero] at h1
    exact Nat.le_zero.1 h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.MonomialsOfPrimes
