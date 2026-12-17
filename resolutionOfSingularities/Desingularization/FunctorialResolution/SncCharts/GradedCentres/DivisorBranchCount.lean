import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.CrossingCentre
import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.LocalizationOfCentres
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.HomogeneousSubidealPrime
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.RadicalsOfParameterProducts
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.span_singleton_mem_minimalPrimes_prod {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {m : ℕ}
    (z : Fin m → A) (hz : Ideal.span (Set.range z) = maximalIdeal A) (hdim : ringKrullDim A = m)
    (S : Finset (Fin m)) {j : Fin m} (hj : j ∈ S) :
    Ideal.span {z j} ∈ (Ideal.span {∏ i ∈ S, z i}).minimalPrimes := by
  classical
  haveI : IsRegularLocalRing A := _root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal z hz hdim
  have hzm : ∀ i, z i ∈ maximalIdeal A := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hli := _root_.Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hz hdim hzm
  have hpr : ∀ i, (Ideal.span ({z i} : Set A)).IsPrime :=
    _root_.Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton z hzm hli
  refine ⟨⟨hpr j, (Ideal.span_singleton_le_span_singleton).2 (Finset.dvd_prod_of_mem z hj)⟩, ?_⟩
  rintro q ⟨hqp, hPq⟩ hqi
  have hPq' : (∏ i ∈ S, z i) ∈ q := hPq (Ideal.mem_span_singleton_self _)
  obtain ⟨i, -, hiq⟩ := hqp.prod_mem_iff.1 hPq'
  have hij : i = j := by
    by_contra h
    exact _root_.Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.notMem_span_singleton_of_ne z hz hdim (Ne.symm h) (hqi hiq)
  subst hij
  exact (Ideal.span_singleton_le_iff_mem _).2 hiq

variable {C : Type u} [CommRing C] [IsNoetherianRing C]

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre (E : Ideal C) (s : ℕ) : Ideal C := by
  classical exact ((Ideal.finite_minimalPrimes_of_isNoetherianRing C E).toFinset.powerset.filter
    (fun G => s ≤ G.card)).inf (fun G => G.sup id)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre_le_iff (E : Ideal C) (s : ℕ) (Q : Ideal C) [hQ : Q.IsPrime] : s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt E Q ↔ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre E s ≤ Q := by
  classical
  set F := (Ideal.finite_minimalPrimes_of_isNoetherianRing C E).toFinset with hF
  have hk : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre E s = (F.powerset.filter (fun G => s ≤ G.card)).inf (fun G => G.sup id) := by
    unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre; rw [hF]
  rw [hk, _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_eq, hQ.inf_le']
  have hset : {p | p ∈ E.minimalPrimes ∧ p ≤ Q} = ↑(F.filter (· ≤ Q)) := by
    ext p; simp [F]
  rw [hset, Set.ncard_coe_finset]
  constructor
  · intro h
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), h⟩,
      Finset.sup_le (fun p hp => (Finset.mem_filter.1 hp).2)⟩
  · rintro ⟨G, hG, hGQ⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hG
    refine hG.2.trans (Finset.card_le_card fun p hp => Finset.mem_filter.2 ⟨hG.1 hp, ?_⟩)
    exact (Finset.le_sup (f := id) hp).trans hGQ

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.exists_mul_mem_minimalPrimeCentre (E : Ideal C) (s : ℕ) (P : Ideal C) [hP' : P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt E P ≤ s)
    (q : Ideal C) (hq : q ∈ E.minimalPrimes) (hqP : q ≤ P) (x : C) (hx : x ∈ q) :
    ∃ t, t ∉ P ∧ t * x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre E s := by
  classical
  set F := (Ideal.finite_minimalPrimes_of_isNoetherianRing C E).toFinset with hF
  have hk : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre E s = (F.powerset.filter (fun G => s ≤ G.card)).inf (fun G => G.sup id) := by
    unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre; rw [hF]
  have hset : {p | p ∈ E.minimalPrimes ∧ p ≤ P} = ↑(F.filter (· ≤ P)) := by
    ext p; simp [F]
  have hcard : (F.filter (· ≤ P)).card ≤ s := by
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_eq, hset, Set.ncard_coe_finset] at hP; exact hP
  have h1 : (1 : C) ∉ P := fun h => hP'.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have key : ∀ G ∈ F.powerset.filter (fun G => s ≤ G.card), ∃ t, t ∉ P ∧ t * x ∈ G.sup id := by
    intro G hG
    rw [Finset.mem_filter, Finset.mem_powerset] at hG
    by_cases hle : G.sup id ≤ P
    · have hGsub : G ⊆ F.filter (· ≤ P) := fun p hp =>
        Finset.mem_filter.2 ⟨hG.1 hp, (Finset.le_sup (f := id) hp).trans hle⟩
      have hGeq : G = F.filter (· ≤ P) := Finset.eq_of_subset_of_card_le hGsub (hcard.trans hG.2)
      have hqG : q ∈ G := by
        rw [hGeq]; exact Finset.mem_filter.2 ⟨by simpa [F] using hq, hqP⟩
      refine ⟨1, h1, ?_⟩
      rw [one_mul]; exact Finset.le_sup (f := id) hqG hx
    · obtain ⟨t, ht, htP⟩ := Set.not_subset.1 hle
      exact ⟨t, htP, Ideal.mul_mem_right x _ ht⟩
  choose! t ht using key
  refine ⟨∏ G ∈ F.powerset.filter (fun G => s ≤ G.card), t G, ?_, ?_⟩
  · intro hmem
    obtain ⟨G, hG, hGP⟩ := hP'.prod_mem_iff.1 hmem
    exact (ht G hG).1 hGP
  · rw [hk, Submodule.mem_finsetInf]
    intro G hG
    rw [← Finset.mul_prod_erase _ _ hG, mul_comm (t G), mul_assoc]
    exact Ideal.mul_mem_left _ _ (ht G hG).2

end

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (h : π ∈ R) (P : Ideal R) [P.IsPrime] :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P = _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt (Ideal.span {(⟨π, h⟩ : R)}) P := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt
  rw [dif_pos h, Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_card (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (h : π ∈ R) (P : Ideal R)
    [P.IsPrime] {d : ℕ} (y : Fin d → R) (S : Finset (Fin d)) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    (hπ : Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, h⟩} =
      Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S, y j)}) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P = S.card := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt R π h P]
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt
  rw [Ideal.map_span, Set.image_singleton]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.minimalPrimeCount_sncIdeal (Localization.AtPrime P) d (fun j => algebraMap R (Localization.AtPrime P) (y j)) S _
    hy.1 hy.2 (by rw [hπ, map_prod])

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_le_of_le_divisorBranchCount (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) (P : Ideal R) [P.IsPrime]
    (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) (h : s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s ≤ P :=
  sInf_le ⟨inferInstance, hP, h⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.minimalPrimeCentre_le_gradedCentre (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (h : π ∈ R) (s : ℕ) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre (Ideal.span {(⟨π, h⟩ : R)}) s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s := by
  refine le_sInf ?_
  rintro P' ⟨hP', -, hs⟩
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt R π h P'] at hs
  exact (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre_le_iff _ s P').1 hs

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_mem_gradedCentre_notMem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ)
    (P : Ideal R) [hP' : P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P < s) : ∃ x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s, x ∉ P := by
  by_cases h : π ∈ R
  · have hn : ¬ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre (Ideal.span {(⟨π, h⟩ : R)}) s ≤ P := by
      rw [← _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre_le_iff, ← _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt R π h P]; exact not_le.2 hP
    obtain ⟨x, hx, hxP⟩ := Set.not_subset.1 hn
    exact ⟨x, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.minimalPrimeCentre_le_gradedCentre R π h s hx, hxP⟩
  · have h0 : ∀ (Q : Ideal R) [Q.IsPrime], _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π Q = 0 := fun Q _ => by unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount; rw [dif_neg h]
    refine ⟨1, ?_, fun h1 => hP'.ne_top ((Ideal.eq_top_iff_one _).2 h1)⟩
    refine Submodule.mem_sInf.2 ?_
    rintro P'' ⟨hP'', -, hs⟩
    rw [h0] at hs hP
    omega

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_homogeneous_mul_mem_gradedCentre (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (h : π ∈ R) (s : ℕ) (P : Ideal R) [P.IsPrime] {d : ℕ} (y : Fin d → R) (S : Finset (Fin d)) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    (hπ : Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, h⟩} =
      Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S, y j)}) (hS : S.card = s)
    (j : Fin d) (hj : j ∈ S) (hyj : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    ∃ t : R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∧ t ∉ P ∧ t * y j ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s := by
  set A := Localization.AtPrime P
  set E : Ideal R := Ideal.span {(⟨π, h⟩ : R)} with hE
  have hq := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.span_singleton_mem_minimalPrimes_prod (fun i => algebraMap R A (y i)) hy.1 hy.2 S hj
  have hEmap : E.map (algebraMap R A) = Ideal.span {∏ i ∈ S, algebraMap R A (y i)} := by
    rw [hE, Ideal.map_span, Set.image_singleton, hπ, map_prod]
  have hmin : (Ideal.span {algebraMap R A (y j)}).comap (algebraMap R A) ∈ E.minimalPrimes := by
    have h2 := hq
    rw [← hEmap, IsLocalization.minimalPrimes_map P.primeCompl A E] at h2
    exact h2
  have hqP : (Ideal.span {algebraMap R A (y j)}).comap (algebraMap R A) ≤ P := by
    have hle : Ideal.span {algebraMap R A (y j)} ≤ maximalIdeal A :=
      le_maximalIdeal (hq.1.1.ne_top)
    have hc : Ideal.comap (algebraMap R A) (maximalIdeal A) = P :=
      IsLocalization.AtPrime.under_maximalIdeal A P
    exact (Ideal.comap_mono hle).trans hc.le
  have hnb : _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt E P ≤ s := by
    rw [← _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt R π h P, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_card R π h P y S hy hπ, hS]
  obtain ⟨t, htP, ht⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.exists_mul_mem_minimalPrimeCentre E s P hnb _ hmin hqP (y j)
    (Ideal.mem_comap.2 (Ideal.mem_span_singleton_self _))
  have htZ : t * y j ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.minimalPrimeCentre_le_gradedCentre R π h s ht
  obtain ⟨m, hm⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.exists_component_not_mem R hR P htP
  exact ⟨⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m, hR t t.2 m⟩, ⟨m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ _⟩, hm,
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.component_mul_mem R hR (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_gradedCentre R π s) hyj htZ m⟩

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
