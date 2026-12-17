import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.IdempotentLocalization
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

open Polynomial

private lemma exists_annihilator_witness {R : Type u} [CommRing R] [IsReduced R]
    [IsNoetherianRing R] {q : Ideal R} (hq : q ∈ minimalPrimes R) :
    ∃ a b : R, a ∉ q ∧ b ∈ q ∧ a * b = 0 ∧ (∀ x, x * a = 0 ↔ x ∈ q) ∧
      a + b ∈ nonZeroDivisors R := by
  classical
  have hqp : q.IsPrime := hq.1.1
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  set T : Set (Ideal R) := minimalPrimes R \ {q} with hT
  have hTfin : T.Finite := hfin.subset Set.sdiff_subset
  have hzero : ∀ x : R, (∀ q' ∈ minimalPrimes R, x ∈ q') → x = 0 := by
    intro x hx
    have hmem : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr hx
    rw [minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hmem
    exact hmem
  have hnotle : ∀ q' ∈ T, ¬ q ≤ q' ∧ ¬ q' ≤ q := by
    intro q' hq'
    obtain ⟨hq'm, hne⟩ := hq'
    have hne' : q' ≠ q := hne
    refine ⟨fun h => hne' ?_, fun h => hne' ?_⟩
    · exact le_antisymm (hq'm.2 ⟨hqp, bot_le⟩ h) h
    · exact le_antisymm h (hq.2 ⟨hq'm.1.1, bot_le⟩ h)
  have hprime : ∀ q' ∈ T, q'.IsPrime := fun q' hq' => hq'.1.1.1
  
  obtain ⟨a, ha, haq⟩ : ∃ a ∈ hTfin.toFinset.inf id, a ∉ q := by
    refine SetLike.not_le_iff_exists.mp fun h => ?_
    obtain ⟨i, hi, hiq⟩ := (hqp.inf_le' (s := hTfin.toFinset) (f := id)).mp h
    exact (hnotle i (hTfin.mem_toFinset.mp hi)).2 hiq
  have haT : ∀ q' ∈ T, a ∈ q' := fun q' hq' =>
    Submodule.mem_finsetInf.mp ha q' (hTfin.mem_toFinset.mpr hq')
  
  obtain ⟨b, hbq, hbT⟩ : ∃ b ∈ q, b ∉ ⋃ i ∈ T, (i : Set R) := by
    refine Set.not_subset.mp fun h => ?_
    obtain ⟨i, hi, hqi⟩ := (Ideal.subset_union_prime_finite hTfin (f := fun i => i) q q
      (fun i hi _ _ => hprime i hi)).mp h
    exact (hnotle i hi).1 hqi
  have hbT' : ∀ q' ∈ T, b ∉ q' := fun q' hq' hb =>
    hbT (Set.mem_iUnion₂.mpr ⟨q', hq', hb⟩)
  have hcases : ∀ q' ∈ minimalPrimes R, q' = q ∨ q' ∈ T := by
    intro q' hq'
    by_cases h : q' = q
    · exact Or.inl h
    · exact Or.inr ⟨hq', h⟩
  refine ⟨a, b, haq, hbq, ?_, ?_, ?_⟩
  · apply hzero
    intro q' hq'
    rcases hcases q' hq' with rfl | h
    · exact q'.mul_mem_left a hbq
    · exact q'.mul_mem_right b (haT q' h)
  · intro x
    constructor
    · intro hx
      have : x * a ∈ q := hx ▸ q.zero_mem
      exact (hqp.mem_or_mem this).resolve_right haq
    · intro hx
      apply hzero
      intro q' hq'
      rcases hcases q' hq' with rfl | h
      · exact q'.mul_mem_right a hx
      · exact q'.mul_mem_left x (haT q' h)
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply hzero
    intro q' hq'
    have hq'p : q'.IsPrime := hq'.1.1
    have hs : a + b ∉ q' := by
      rcases hcases q' hq' with rfl | h
      · intro hab
        apply haq
        simpa using q'.sub_mem hab hbq
      · intro hab
        apply hbT' q' h
        simpa using q'.sub_mem hab (haT q' h)
    exact (hq'p.mem_or_mem (hx ▸ q'.zero_mem)).resolve_right hs

theorem exists_idempotent_localization_isDomain {R : Type u} [CommRing R] [IsReduced R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (p : Ideal R) [p.IsPrime] :
    ∃ e : R, IsIdempotentElem e ∧ e ∉ p ∧ IsDomain (Localization.Away e) ∧
      IsIntegrallyClosed (Localization.Away e) := by
  classical
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := p) bot_le
  have hqm : q ∈ minimalPrimes R := hq
  haveI : q.IsPrime := hq.1.1
  obtain ⟨a, b, haq, hbq, hab, hann, hs⟩ := exists_annihilator_witness hqm
  let K := FractionRing R
  let f : K := IsLocalization.mk' K a (⟨a + b, hs⟩ : nonZeroDivisors R)
  have hsK : algebraMap R K (a + b) * f = algebraMap R K a := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec K a (⟨a + b, hs⟩ : nonZeroDivisors R)
  have hu : IsUnit (algebraMap R K (a + b)) :=
    IsLocalization.map_units K (⟨a + b, hs⟩ : nonZeroDivisors R)
  have hff : f * f = f := by
    apply (hu.mul hu).mul_left_cancel
    calc algebraMap R K (a + b) * algebraMap R K (a + b) * (f * f)
        = (algebraMap R K (a + b) * f) * (algebraMap R K (a + b) * f) := by ring
      _ = algebraMap R K (a * a) := by rw [hsK, map_mul]
      _ = algebraMap R K ((a + b) * a) := by
          congr 1
          rw [add_mul, mul_comm b a, hab, add_zero]
      _ = algebraMap R K (a + b) * algebraMap R K (a + b) * f := by
          rw [map_mul, ← hsK]
          ring
  have hint : IsIntegral R f := by
    refine ⟨X ^ 2 - X, monic_X_pow_sub (degree_X_le.trans_lt ?_), ?_⟩
    · exact_mod_cast one_lt_two
    · simp [pow_two, hff]
  obtain ⟨e, he⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  have hinj := IsFractionRing.injective R K
  have hidem : IsIdempotentElem e := by
    apply hinj
    rw [map_mul, he, hff]
  have hes : e * (a + b) = a := by
    apply hinj
    rw [map_mul, he, mul_comm, hsK]
  have hmem : ∀ x, e * x = 0 ↔ x ∈ q := by
    intro x
    rw [← hann]
    constructor
    · intro hx
      rw [← hes, show x * (e * (a + b)) = (e * x) * (a + b) by ring, hx, zero_mul]
    · intro hx
      rw [← mul_right_mem_nonZeroDivisors_eq_zero_iff hs]
      rw [show e * x * (a + b) = x * (e * (a + b)) by ring, hes, hx]
  have hep : e ∉ p := by
    intro hep
    have h1 : (1 - e) ∈ q := by
      rw [← hmem]
      rw [mul_sub, mul_one, hidem.eq, sub_self]
    have : (1 : R) ∈ p := by
      simpa using p.add_mem hep (hqp h1)
    exact (Ideal.IsPrime.ne_top ‹p.IsPrime›) ((Ideal.eq_top_iff_one p).mpr this)
  haveI hdom : IsDomain (Localization.Away e) := away_idempotent_isDomain hidem q hmem
  exact ⟨e, hidem, hep, hdom, away_idempotent_isIntegrallyClosed hidem⟩

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity
