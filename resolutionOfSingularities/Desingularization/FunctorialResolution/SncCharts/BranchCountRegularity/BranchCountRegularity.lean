import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ParameterAndBranchProperties
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.RadicalsOfParameterProducts
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
namespace Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hdim, ← hz]
  have h1 : (Ideal.span (Set.range z)).spanFinrank ≤ (Set.range z).ncard :=
    Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range z)
  have h2 : (Set.range z).ncard ≤ m := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    simp
  exact_mod_cast h1.trans h2

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.minimalPrimeCount_sncIdeal : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.MinimalPrimeCountOfSncIdeal.{u} := by
  intro R _ _ _ m z S I hz hdim hrad
  classical
  have : IsRegularLocalRing R := _root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal z hz hdim
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hli := _root_.Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hz hdim hzm
  have hpr : ∀ i, (Ideal.span ({z i} : Set R)).IsPrime :=
    _root_.Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton z hzm hli
  have hne : ∀ i j, i ≠ j → z j ∉ Ideal.span ({z i} : Set R) := fun i j hij =>
    _root_.Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.notMem_span_singleton_of_ne z hz hdim hij
  have hmin : I.minimalPrimes = (fun i => Ideal.span ({z i} : Set R)) '' (S : Set (Fin m)) := by
    rw [← Ideal.radical_minimalPrimes, hrad, Ideal.radical_minimalPrimes]
    ext q
    constructor
    · intro hq
      have hqp : q.IsPrime := hq.1.1
      have hPq : (∏ i ∈ S, z i) ∈ q := hq.1.2 (Ideal.mem_span_singleton_self _)
      obtain ⟨i, hiS, hiq⟩ := hqp.prod_mem_iff.1 hPq
      refine ⟨i, hiS, ?_⟩
      have hle : Ideal.span ({z i} : Set R) ≤ q := (Ideal.span_singleton_le_iff_mem _).2 hiq
      refine le_antisymm hle (hq.2 ⟨hpr i, ?_⟩ hle)
      exact (Ideal.span_singleton_le_span_singleton).2 (Finset.dvd_prod_of_mem z hiS)
    · rintro ⟨i, hiS, rfl⟩
      refine ⟨⟨hpr i, (Ideal.span_singleton_le_span_singleton).2 (Finset.dvd_prod_of_mem z hiS)⟩, ?_⟩
      rintro q ⟨hqp, hPq⟩ hqi
      have hPq' : (∏ i ∈ S, z i) ∈ q := hPq (Ideal.mem_span_singleton_self _)
      obtain ⟨j, hjS, hjq⟩ := hqp.prod_mem_iff.1 hPq'
      have hji : j = i := by
        by_contra h
        exact hne i j (Ne.symm h) (hqi hjq)
      subst hji
      exact (Ideal.span_singleton_le_iff_mem _).2 hjq
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount
  rw [hmin, Set.ncard_image_of_injective, Set.ncard_coe_finset]
  intro i j hij
  by_contra h
  have h' : Ideal.span ({z i} : Set R) = Ideal.span ({z j} : Set R) := hij
  exact hne i j h (h' ▸ Ideal.mem_span_singleton_self (z j))

end

end Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
