import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DivisibilityInImages
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.MinimalPrimesOfHeightOne
universe u

section

open IsLocalRing

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] [IsDomain B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_eq_uniformizer_pow_mul [IsNoetherianRing B] {p : Ideal A} [p.IsPrime] (hP : (p.map (algebraMap A B)).IsPrime) {π : A}
    (hπp : π ∈ p) (hπ : ∀ x ∈ p, ∃ s ∉ p, π ∣ s * x) {b : B} (hb : b ≠ 0) :
    ∃ (c : ℕ) (s0 : A) (w : B), s0 ∉ p ∧ w ∉ p.map (algebraMap A B) ∧
      algebraMap A B s0 * b = algebraMap A B π ^ c * w := by
  set P := p.map (algebraMap A B) with hPdef
  let Qc : ℕ → Prop := fun c => ∃ s ∉ p, algebraMap A B π ^ c ∣ algebraMap A B s * b
  have hQ0 : Qc 0 := ⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
    by simp⟩
  have hex : ∃ c, ¬ Qc c := by
    by_contra! hall
    let L := Localization.AtPrime P
    have : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
    have hbL : algebraMap B L b ∈ ⨅ c : ℕ, maximalIdeal L ^ c := by
      refine Submodule.mem_iInf _ |>.mpr fun c => ?_
      obtain ⟨s, hs, z, hz⟩ := hall c
      have hsu : IsUnit (algebraMap B L (algebraMap A B s)) :=
        IsLocalization.map_units L (⟨algebraMap A B s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.algebraMap_notMem_map_of_notMem hs⟩ : P.primeCompl)
      have hπL : algebraMap B L (algebraMap A B π) ∈ maximalIdeal L := by
        have hc : (maximalIdeal L).comap (algebraMap B L) = P := Localization.AtPrime.under_maximalIdeal
        rw [← Ideal.mem_comap, hc]
        exact Ideal.mem_map_of_mem _ hπp
      have : algebraMap B L b = hsu.unit⁻¹ * (algebraMap B L (algebraMap A B π) ^ c * algebraMap B L z) := by
        rw [← map_pow, ← map_mul, ← hz, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπL c))
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal L).ne_top, Ideal.mem_bot] at hbL
    exact hb ((IsLocalization.injective L P.primeCompl_le_nonZeroDivisors) (by rw [hbL, map_zero]))
  have hex' : ∃ c, ¬ Qc (c + 1) := by
    obtain ⟨c, hc⟩ := hex
    rcases c with _ | c
    · exact absurd hQ0 hc
    · exact ⟨c, hc⟩
  classical
  let c0 := Nat.find hex'
  have hnot : ¬ Qc (c0 + 1) := Nat.find_spec hex'
  have hyes : Qc c0 := by
    rcases hc0 : c0 with _ | k
    · exact hQ0
    · have hk : k < c0 := by omega
      have := Nat.find_min hex' hk
      exact not_not.mp this
  obtain ⟨s0, hs0, w, hw⟩ := hyes
  refine ⟨c0, s0, w, hs0, fun hwP => hnot ?_, hw⟩
  obtain ⟨s', hs', z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_dvd_mul_of_mem_map (B := B) hπ hwP
  refine ⟨s' * s0, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hs' hs0, z, ?_⟩
  rw [map_mul, mul_assoc, hw, pow_succ]
  linear_combination (algebraMap A B π ^ c0) * hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.ne_bot_and_height_le_one_of_mem_minimalPrimes [IsDomain A] [IsNoetherianRing A] {f : A} (hf : f ≠ 0) {p : Ideal A}
    (hp : p ∈ (Ideal.span {f}).minimalPrimes) : p ≠ ⊥ ∧ p.height ≤ 1 := by
  refine ⟨fun h => hf ?_, ?_⟩
  · have := hp.1.2 (Ideal.mem_span_singleton_self f)
    rwa [h, Ideal.mem_bot] at this
  · have : (Ideal.span {f}).IsPrincipal := ⟨⟨f, rfl⟩⟩
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_minimalPrime_map_eq_of_height_one [IsDomain A] {f : A} (hf : f ≠ 0)
    (hmap : ∀ p ∈ (Ideal.span {f}).minimalPrimes, (p.map (algebraMap A B)).IsPrime)
    (Q : Ideal B) [Q.IsPrime] (hQ : Q.height = 1) (hfQ : algebraMap A B f ∈ Q) :
    ∃ p ∈ (Ideal.span {f}).minimalPrimes, Q = p.map (algebraMap A B) := by
  have hle : Ideal.span {f} ≤ Q.comap (algebraMap A B) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfQ
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨p, hp, ?_⟩
  have := hmap p hp
  have hPQ : p.map (algebraMap A B) ≤ Q := Ideal.map_le_iff_le_comap.mpr hpQ
  have hP0 : p.map (algebraMap A B) ≠ ⊥ := by
    intro h
    have hfp : algebraMap A B f ∈ p.map (algebraMap A B) :=
      Ideal.mem_map_of_mem _ (hp.1.2 (Ideal.mem_span_singleton_self f))
    rw [h, Ideal.mem_bot] at hfp
    exact hf (FaithfulSMul.algebraMap_injective A B (by rw [hfp, map_zero]))
  by_contra hne
  have hlt : p.map (algebraMap A B) < Q := lt_of_le_of_ne hPQ (Ne.symm hne)
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h5 : 1 ≤ (p.map (algebraMap A B)).height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]; exact hP0
  have h6 : (2 : ℕ∞) ≤ (p.map (algebraMap A B)).height + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := by gcongr
  have : (2 : ℕ∞) ≤ 1 := hQ ▸ h6.trans h3
  exact absurd this (by decide)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.MinimalPrimesOfHeightOne
