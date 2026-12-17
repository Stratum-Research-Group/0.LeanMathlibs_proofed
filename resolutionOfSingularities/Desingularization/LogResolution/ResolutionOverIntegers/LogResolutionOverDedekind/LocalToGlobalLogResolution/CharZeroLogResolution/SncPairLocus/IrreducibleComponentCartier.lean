import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.UniqueFactorizationOfRegularRing
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothLocusRegularStalk
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace ComponentCartierDivisor

theorem exists_map_eq_span_ne_zero_of_mem_minimalPrimes {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime R p]
    [IsDomain R] [UniqueFactorizationMonoid R] (I J : Ideal A) (hI : I ∈ J.minimalPrimes) (hIp : I ≤ p) (d : R) (hd : d ≠ 0)
    (hJ : J.map (algebraMap A R) = Ideal.span {d}) : ∃ π : R, π ≠ 0 ∧ I.map (algebraMap A R) = Ideal.span {π} := by
  have hIpr : I.IsPrime := hI.1.1
  have hdisj : Disjoint (p.primeCompl : Set A) (I : Set A) := by
    rw [Set.disjoint_left]
    intro a ha haI
    exact ha (hIp haI)
  have hP : (I.map (algebraMap A R)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl R I hIpr hdisj
  have hdP : d ∈ I.map (algebraMap A R) := by
    have h1 : J.map (algebraMap A R) ≤ I.map (algebraMap A R) := Ideal.map_mono hI.1.2
    rw [hJ] at h1
    exact h1 (Ideal.mem_span_singleton_self d)
  obtain ⟨f, hf, hfd⟩ := UniqueFactorizationMonoid.exists_prime_factors d hd
  have hfP : f.prod ∈ I.map (algebraMap A R) := by
    obtain ⟨w, hw⟩ := hfd.symm
    rw [← hw]
    exact Ideal.mul_mem_right _ _ hdP
  obtain ⟨π, hπf, hπP⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hP f).1 hfP
  have hπ : Prime π := hf π hπf
  have hπd : π ∣ d := (Multiset.dvd_prod hπf).trans hfd.dvd
  have hQ : ((Ideal.span {π}).comap (algebraMap A R)).IsPrime := by
    have hQpr : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
    exact Ideal.comap_isPrime _ _
  have hJQ : J ≤ (Ideal.span {π}).comap (algebraMap A R) := by
    rw [← Ideal.map_le_iff_le_comap, hJ, Ideal.span_singleton_le_span_singleton]
    exact hπd
  have hQI : (Ideal.span {π}).comap (algebraMap A R) ≤ I := by
    have h1 : (Ideal.span {π}).comap (algebraMap A R) ≤ (I.map (algebraMap A R)).comap (algebraMap A R) :=
      Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 hπP)
    have h2 : (I.map (algebraMap A R)).comap (algebraMap A R) = I :=
      IsLocalization.under_map_of_isPrime_disjoint p.primeCompl R hIpr hdisj
    rwa [h2] at h1
  have hIQ : I ≤ (Ideal.span {π}).comap (algebraMap A R) := hI.2 ⟨hQ, hJQ⟩ hQI
  refine ⟨π, hπ.ne_zero, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 hπP)⟩
  rw [Ideal.map_le_iff_le_comap]
  exact hIQ

theorem fromSpec_mem_support_iff {X : Scheme.{u}} (D : X.IdealSheafData) (U : X.affineOpens) (q : PrimeSpectrum Γ(X, U.1)) :
    U.2.fromSpec q ∈ D.support ↔ D.ideal U ≤ q.asIdeal := by
  have hq : U.2.fromSpec q ∈ U.1 := by
    have h1 : U.2.fromSpec q ∈ Set.range U.2.fromSpec := Set.mem_range_self (f := U.2.fromSpec) q
    rw [U.2.range_fromSpec] at h1
    exact h1
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hq]
  have h2 := U.2.fromSpec_preimage_zeroLocus (D.ideal U : Set Γ(X, U.1))
  have h3 : q ∈ U.2.fromSpec ⁻¹' X.zeroLocus (U := U.1) (D.ideal U : Set Γ(X, U.1)) ↔
      q ∈ PrimeSpectrum.zeroLocus (D.ideal U : Set Γ(X, U.1)) := Set.ext_iff.1 h2 q
  exact h3

theorem vanishingIdeal_ideal_mem_minimalPrimes {X : Scheme.{u}} (D : X.IdealSheafData) {q : ℕ} (V : Fin q → TopologicalSpace.Closeds X)
    (hV : IsIrreducibleComponentList (D.support : Set X) V) (j : Fin q) (U : X.affineOpens) (x : X) (hxU : x ∈ U.1) (hxV : x ∈ V j) :
    (Scheme.IdealSheafData.vanishingIdeal (V j)).ideal U ∈ (D.ideal U).minimalPrimes := by
  obtain ⟨hirr, hun, hinj⟩ := hV
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hne : ((V j : Set X) ∩ Set.range U.2.fromSpec).Nonempty := by
    rw [U.2.range_fromSpec]
    exact ⟨x, hxV, hxU⟩
  have hoi : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have hT : IsIrreducible (U.2.fromSpec ⁻¹' (V j : Set X)) :=
    (hirr j).preimage U.2.fromSpec.isOpenEmbedding hne
  refine ⟨⟨PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.1 hT, ?_⟩, ?_⟩
  · rw [← PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal]
    intro t ht
    have h1 : U.2.fromSpec t ∈ D.support := by
      have : U.2.fromSpec t ∈ (D.support : Set X) := by
        rw [← hun]
        exact Set.mem_iUnion.2 ⟨j, ht⟩
      exact this
    exact (fromSpec_mem_support_iff D U t).1 h1
  · rintro Q ⟨hQ, hDQ⟩ hQI
    let pt : PrimeSpectrum Γ(X, U.1) := ⟨Q, hQ⟩
    have h1 : U.2.fromSpec pt ∈ (D.support : Set X) := (fromSpec_mem_support_iff D U pt).2 hDQ
    rw [← hun] at h1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
    have hcl : IsClosed (U.2.fromSpec ⁻¹' (V i : Set X)) := (V i).isClosed.preimage U.2.fromSpec.continuous
    have h2 : U.2.fromSpec ⁻¹' (V j : Set X) ⊆ U.2.fromSpec ⁻¹' (V i : Set X) := by
      intro t ht
      have h3 : t ∈ closure ({pt} : Set (PrimeSpectrum Γ(X, U.1))) := by
        rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.vanishingIdeal_singleton]
        intro a ha
        exact (PrimeSpectrum.mem_vanishingIdeal _ _).1 (hQI ha) t ht
      exact (hcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 hi)) h3
    have h4 : (V j : Set X) ⊆ (V i : Set X) ∪ (U.1 : Set X)ᶜ := by
      intro y hy
      by_cases hyU : y ∈ U.1
      · left
        have h5 : U.2.fromSpec (U.2.primeIdealOf ⟨y, hyU⟩) = y := U.2.fromSpec_primeIdealOf ⟨y, hyU⟩
        have h6 : U.2.primeIdealOf ⟨y, hyU⟩ ∈ U.2.fromSpec ⁻¹' (V j : Set X) := by
          show U.2.fromSpec (U.2.primeIdealOf ⟨y, hyU⟩) ∈ (V j : Set X)
          rw [h5]; exact hy
        have h7 := h2 h6
        have h8 : U.2.fromSpec (U.2.primeIdealOf ⟨y, hyU⟩) ∈ (V i : Set X) := h7
        rwa [h5] at h8
      · right; exact hyU
    have h9 := isPreirreducible_iff_isClosed_union_isClosed.1 (hirr j).2 _ _ (V i).isClosed
      U.1.isOpen.isClosed_compl h4
    have hji : (V j : Set X) ⊆ V i := by
      rcases h9 with h | h
      · exact h
      · exact absurd hxU (h hxV)
    have hij : j = i := hinj j i hji
    subst hij
    intro a ha
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).1 ha pt hi

theorem vanishingIdeal_ideal_eq_top_of_subset_compl {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (U : X.affineOpens) (h : (U.1 : Set X) ⊆ (T : Set X)ᶜ) :
    (Scheme.IdealSheafData.vanishingIdeal T).ideal U = ⊤ := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Ideal.eq_top_iff_one, PrimeSpectrum.mem_vanishingIdeal]
  intro t ht
  have h1 : U.2.fromSpec t ∈ Set.range U.2.fromSpec := Set.mem_range_self (f := U.2.fromSpec) t
  rw [U.2.range_fromSpec] at h1
  exact absurd ht (h h1)

end ComponentCartierDivisor

theorem isEffectiveCartierOfIrreducibleComponent : IsEffectiveCartierOfIrreducibleComponent.{u} := by
  intro k _ _ X p _ _ _ D hD q V hV j
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  refine (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isInvertibleAt_iff_isEffectiveCartier X _).1 fun x => ?_
  by_cases hxV : x ∈ V j
  · obtain ⟨_, ⟨U0, hU0, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let U : X.affineOpens := ⟨U0, hU0⟩
    obtain ⟨d, hd, hDd⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isInvertibleAt_iff_isEffectiveCartier X D).2 hD x
    have hk : IsRegularLocalRing ((Spec (CommRingCat.of k)).presheaf.stalk (p x)) :=
      IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (CommRingCat.of k) (p x)).commRingCatIsoToRingEquiv.symm
    have hreg : IsRegularLocalRing (X.presheaf.stalk x) :=
      Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_stalk_of_mem_smoothLocus p x (by rw [p.smoothLocus_eq_top]; trivial) hk
    obtain ⟨hdom, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (X.presheaf.stalk x)
    let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
    have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal :=
      U.2.isLocalization_stalk ⟨x, hxU⟩
    have hIp : (Scheme.IdealSheafData.vanishingIdeal (V j)).ideal U ≤ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal := by
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      intro a ha
      refine (PrimeSpectrum.mem_vanishingIdeal _ _).1 ha _ ?_
      show U.2.fromSpec (U.2.primeIdealOf ⟨x, hxU⟩) ∈ (V j : Set X)
      rw [U.2.fromSpec_primeIdealOf ⟨x, hxU⟩]
      exact hxV
    have hJ : (D.ideal U).map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) = Ideal.span {d} := by
      rw [← hDd, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ D x U hxU]
      rfl
    obtain ⟨π, hπ, hIπ⟩ := ComponentCartierDivisor.exists_map_eq_span_ne_zero_of_mem_minimalPrimes (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal _ _ (ComponentCartierDivisor.vanishingIdeal_ideal_mem_minimalPrimes D V hV j U x hxU hxV) hIp d
      (nonZeroDivisors.ne_zero hd) hJ
    refine ⟨π, mem_nonZeroDivisors_of_ne_zero hπ, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ _ x U hxU]
    exact hIπ
  · obtain ⟨_, ⟨U0, hU0, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (V j : Set X)ᶜ from hxV) (V j).isClosed.isOpen_compl
    let U : X.affineOpens := ⟨U0, hU0⟩
    refine ⟨1, one_mem _, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ _ x U hxU]
    have htop := ComponentCartierDivisor.vanishingIdeal_ideal_eq_top_of_subset_compl (V j) U hUV
    rw [htop, Ideal.map_top, Ideal.span_singleton_one]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
