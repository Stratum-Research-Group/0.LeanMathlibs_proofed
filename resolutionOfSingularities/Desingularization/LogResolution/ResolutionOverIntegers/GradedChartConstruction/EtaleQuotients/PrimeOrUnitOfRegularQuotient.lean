import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.EtaleQuotients.RegularQuotientPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients

namespace RegularQuotientByPrime

universe u

theorem prime_or_isUnit_algebraMap_of_isRegularRing_quotient {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (Q : Ideal S) [Q.IsPrime]
    [IsLocalization.AtPrime R Q] (y : S) (hreg : IsRegularRing (S ⧸ Ideal.span {y}))
    (hy0 : algebraMap S R y ≠ 0) : Prime (algebraMap S R y) ∨ IsUnit (algebraMap S R y) := by
  by_cases hyQ : y ∈ Q
  swap
  · right
    exact IsLocalization.map_units R (⟨y, hyQ⟩ : Q.primeCompl)
  left
  let mk := Ideal.Quotient.mk (Ideal.span {y})
  let Qb : Ideal (S ⧸ Ideal.span {y}) := Q.map mk
  have hker : RingHom.ker mk ≤ Q := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact hyQ
  have : Qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hQQ : Qb.comap mk = Q := by
    rw [Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective Q]
    exact sup_eq_left.mpr hker
  have : IsRegularLocalRing (Localization.AtPrime Qb) := inferInstance
  have : IsDomain (Localization.AtPrime Qb) := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain _
  have hM : (Qb.comap mk).primeCompl = Q.primeCompl := by
    ext x
    simp only [Ideal.mem_primeCompl_iff, hQQ]
  have : IsLocalization.AtPrime R (Qb.comap mk) := by
    unfold IsLocalization.AtPrime
    rw [hM]
    infer_instance
  let e := IsLocalization.algEquiv (Qb.comap mk).primeCompl R (Localization.AtPrime (Qb.comap mk))
  let Φ := Localization.localRingHom (Qb.comap mk) Qb mk rfl
  let ψ : R →+* Localization.AtPrime Qb := Φ.comp e.toRingEquiv.toRingHom
  have hker2 : RingHom.ker ψ = Ideal.span {algebraMap S R y} := by
    apply le_antisymm
    · intro z hz
      have h1 : e z ∈ RingHom.ker Φ := hz
      have h2 := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span y Qb h1
      rw [Ideal.mem_span_singleton] at h2 ⊢
      obtain ⟨c, hc⟩ := h2
      refine ⟨e.symm c, e.injective ?_⟩
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      exact hc
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show Φ (e (algebraMap S R y)) = 0
      rw [AlgEquiv.commutes, Localization.localRingHom_to_map]
      rw [show mk y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self y),
        map_zero]
  have hP : (Ideal.span {algebraMap S R y}).IsPrime := hker2 ▸ RingHom.ker_isPrime ψ
  exact (Ideal.span_singleton_prime hy0).mp hP

end RegularQuotientByPrime

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.RegularQuotients
