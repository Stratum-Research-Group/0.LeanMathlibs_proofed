import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
namespace NagataCriterion

theorem isOpen_of_stableUnderGeneralization_of_exists_basicOpen {A : Type*} [CommRing A] [IsNoetherianRing A] (E : Set (PrimeSpectrum A))
    (hgen : ∀ x y : PrimeSpectrum A, x ≤ y → y ∈ E → x ∈ E)
    (hloc : ∀ x ∈ E, ∃ g : A, g ∉ x.asIdeal ∧ ∀ y : PrimeSpectrum A, x ≤ y → g ∉ y.asIdeal → y ∈ E) :
    IsOpen E := by
  classical
  rw [← isClosed_compl_iff]
  set I := PrimeSpectrum.vanishingIdeal (Eᶜ) with hI
  have hmin : ∀ q ∈ I.minimalPrimes, ∀ hq : q.IsPrime, (⟨q, hq⟩ : PrimeSpectrum A) ∉ E := by
    intro q hq hqp hE
    obtain ⟨g, hg, hU⟩ := hloc _ hE
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A I
    have hex : ∀ q' ∈ I.minimalPrimes, q' ≠ q → ∃ h ∈ q', h ∉ q := by
      intro q' hq' hne
      by_contra hc
      push Not at hc
      exact hne (le_antisymm hc (hq.2 hq'.1 hc))
    choose! h hh using hex
    let H := ∏ q' ∈ hfin.toFinset.erase q, h q'
    have hH : H ∉ q := by
      intro hmem
      obtain ⟨q', hq', hq'q⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hqp)).1 hmem
      obtain ⟨hne, hq'm⟩ := Finset.mem_erase.1 hq'
      exact (hh q' ((Set.Finite.mem_toFinset hfin).1 hq'm) hne).2 hq'q
    have hgH : g * H ∈ I := by
      rw [hI, PrimeSpectrum.mem_vanishingIdeal]
      intro y hy
      have hIy : I ≤ y.asIdeal := by
        intro a ha
        rw [hI, PrimeSpectrum.mem_vanishingIdeal] at ha
        exact ha y hy
      obtain ⟨q', hq', hle⟩ := Ideal.exists_minimalPrimes_le hIy
      by_cases hqq : q' = q
      · subst hqq
        have hgy : g ∈ y.asIdeal := by
          by_contra hgy
          exact hy (hU y hle hgy)
        exact Ideal.mul_mem_right _ _ hgy
      · refine Ideal.mul_mem_left _ _ (hle ?_)
        have hmem : q' ∈ hfin.toFinset.erase q :=
          Finset.mem_erase.2 ⟨hqq, (Set.Finite.mem_toFinset hfin).2 hq'⟩
        exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hmem) (hh q' hq' hqq).1
    have : g * H ∈ q := hq.1.2 hgH
    rcases hqp.mem_or_mem this with h1 | h1
    · exact hg h1
    · exact hH h1
  rw [PrimeSpectrum.isClosed_iff_zeroLocus_ideal]
  refine ⟨I, ?_⟩
  ext y
  constructor
  · intro hy a ha
    rw [hI, SetLike.mem_coe, PrimeSpectrum.mem_vanishingIdeal] at ha
    exact ha y hy
  · intro hy hyE
    have hIy : I ≤ y.asIdeal := hy
    obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le hIy
    exact hmin q hq hq.1.1 (hgen ⟨q, hq.1.1⟩ y hle hyE)

end NagataCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
