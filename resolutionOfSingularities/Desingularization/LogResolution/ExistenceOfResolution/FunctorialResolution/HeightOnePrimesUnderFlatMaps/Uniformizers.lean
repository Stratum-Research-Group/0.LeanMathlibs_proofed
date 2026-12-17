import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.FlatRelations
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.Uniformizers
universe u

section

open IsLocalRing

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_uniformizer_of_height_le_one {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (p : Ideal A) [p.IsPrime] (hp0 : p ≠ ⊥) (hp1 : p.height ≤ 1) :
    ∃ π ∈ p, π ≠ 0 ∧ ∀ x ∈ p, ∃ s ∉ p, π ∣ s * x := by
  let L := Localization.AtPrime p
  have : IsIntegrallyClosed L :=
    isIntegrallyClosed_of_isLocalization L p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hcomap : (maximalIdeal L).comap (algebraMap A L) = p := Localization.AtPrime.under_maximalIdeal
  have hmax0 : maximalIdeal L ≠ ⊥ := by
    intro h
    apply hp0
    rw [← hcomap, h, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp
      (IsLocalization.injective L p.primeCompl_le_nonZeroDivisors)
  have hnf : ¬ IsField L := fun h => hmax0 ((isField_iff_maximalIdeal_eq).mp h)
  have hhtL : (maximalIdeal L).height ≤ 1 := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := L)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p L] at h1
    have h2 : (maximalIdeal L).height = p.height := by exact_mod_cast h1
    rw [h2]; exact hp1
  have h4 : IsIntegrallyClosed L ∧ ∃! P : Ideal L, P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨inferInstance, maximalIdeal L, ⟨hmax0, inferInstance⟩, fun P ⟨hP0, hPp⟩ => ?_⟩
    by_contra hne
    have hlt : P < maximalIdeal L := lt_of_le_of_ne (le_maximalIdeal hPp.ne_top) hne
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h5 : 1 ≤ P.height := by
      rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]; exact hP0
    have h6 : (2 : ℕ∞) ≤ P.height + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ P.height + 1 := by gcongr
    have : (2 : ℕ∞) ≤ 1 := h6.trans (h3.trans hhtL)
    exact absurd this (by decide)
  have hprin : (maximalIdeal L).IsPrincipal := ((IsDiscreteValuationRing.TFAE L hnf).out 4 5).mp h4
  obtain ⟨g, hg⟩ := hprin.principal
  obtain ⟨⟨x, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl g
  have hgmem : IsLocalization.mk' L x (⟨s, hs⟩ : p.primeCompl) ∈ maximalIdeal L := by
    rw [hg]; exact Ideal.mem_span_singleton_self _
  have hx : x ∈ p := by
    rw [← hcomap, Ideal.mem_comap, ← IsLocalization.mk'_spec L x (⟨s, hs⟩ : p.primeCompl)]
    exact Ideal.mul_mem_right _ _ hgmem
  refine ⟨x, hx, ?_, ?_⟩
  · rintro rfl
    apply hmax0
    rw [hg]; simp
  · intro y hy
    have hyL : algebraMap A L y ∈ maximalIdeal L := by
      rw [← Ideal.mem_comap, hcomap]; exact hy
    rw [hg, Ideal.mem_span_singleton'] at hyL
    obtain ⟨z, hz⟩ := hyL
    obtain ⟨⟨w, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hz
    obtain ⟨⟨c, hc⟩, hcz⟩ := (IsLocalization.eq_iff_exists p.primeCompl L).mp hz
    refine ⟨c * (t * s), ?_, ⟨w * c, ?_⟩⟩
    · exact fun h => (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).mp h |>.elim hc
        (fun h' => (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).mp h' |>.elim ht hs)
    · simp only [Submonoid.coe_mul] at hcz
      linear_combination (-1 : A) * hcz

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.Uniformizers
