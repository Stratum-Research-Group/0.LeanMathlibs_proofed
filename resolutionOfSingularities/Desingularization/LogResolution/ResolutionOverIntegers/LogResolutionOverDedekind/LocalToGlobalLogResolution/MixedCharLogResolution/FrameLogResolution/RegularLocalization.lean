import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FiniteFreeResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum

universe u

open IsLocalRing

theorem isRegularRing_localization_atPrime (R : Type u) [CommRing R] [IsRegularRing R] (q : Ideal R)
    [q.IsPrime] : IsRegularRing (Localization.AtPrime q) := by
  rw [isRegularRing_iff]
  intro Q hQ
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (Q.comap (algebraMap R (Localization.AtPrime q))).primeCompl
    (Localization.AtPrime (Q.comap (algebraMap R (Localization.AtPrime q))))
    (Localization.AtPrime Q)).toRingEquiv

theorem ringKrullDim_localization_lt (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (q : Ideal R) [q.IsPrime] (hq : q ≠ maximalIdeal R) :
    ringKrullDim (Localization.AtPrime q) < ringKrullDim R := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have hlt : q < maximalIdeal R :=
    lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hq
  exact_mod_cast Ideal.height_strict_mono_of_isPrime_of_isPrime hlt

theorem exists_eq_span_of_mem_minimalPrimes {B : Type u} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] (P : Ideal B) (a : B) (ha : a ≠ 0)
    (hP : P ∈ (Ideal.span {a}).minimalPrimes) : ∃ π : B, P = Ideal.span {π} := by
  have hPp : P.IsPrime := hP.1.1
  have haP : a ∈ P := hP.1.2 (Ideal.mem_span_singleton_self a)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod ha
  have hprod : (UniqueFactorizationMonoid.factors a).prod ∈ P := by
    have : (UniqueFactorizationMonoid.factors a).prod = a * ((u⁻¹ : Bˣ) : B) :=
      (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [this]
    exact P.mul_mem_right _ haP
  obtain ⟨π, hπ, hπP⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hPp _).mp hprod
  have hπp : Prime π := UniqueFactorizationMonoid.prime_of_factor π hπ
  refine ⟨π, le_antisymm ?_ ?_⟩
  · refine hP.2 ⟨(Ideal.span_singleton_prime hπp.ne_zero).mpr hπp, ?_⟩ ?_
    · exact Ideal.span_singleton_le_span_singleton.mpr
        (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
    · exact (Ideal.span_singleton_le_iff_mem _).mpr hπP
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hπP

theorem exists_local_generator_of_mem_minimalPrimes {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (P q : Ideal R) [P.IsPrime] [q.IsPrime] (a : R) (ha : a ≠ 0)
    (hP : P ∈ (Ideal.span {a}).minimalPrimes)
    (hU : UniqueFactorizationMonoid (Localization.AtPrime q)) :
    ∃ p ∈ P, ∃ s ∉ q, ∀ y ∈ P, s * y ∈ Ideal.span {p} := by
  classical
  by_cases hPq : P ≤ q
  swap
  · obtain ⟨p, hpP, hpq⟩ := Set.not_subset.mp hPq
    exact ⟨p, hpP, p, hpq, fun y _ => Ideal.mem_span_singleton'.mpr ⟨y, mul_comm _ _⟩⟩
  have hdisj : Disjoint (q.primeCompl : Set R) P := by
    rw [Set.disjoint_left]
    intro z hz hzP
    exact hz (hPq hzP)
  have hinj := IsLocalization.injective (Localization.AtPrime q)
    (Ideal.primeCompl_le_nonZeroDivisors q)
  have hmin' : P.map (algebraMap R (Localization.AtPrime q)) ∈
      (Ideal.span {algebraMap R (Localization.AtPrime q) a}).minimalPrimes := by
    have := IsLocalization.minimalPrimes_map q.primeCompl (Localization.AtPrime q)
      (Ideal.span {a})
    rw [Ideal.map_span, Set.image_singleton] at this
    rw [this, Set.mem_preimage,
      IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q)
      ‹P.IsPrime› hdisj]
    exact hP
  have ha' : algebraMap R (Localization.AtPrime q) a ≠ 0 := fun h0 =>
    ha (hinj (h0.trans (map_zero _).symm))
  obtain ⟨π, hπ⟩ := exists_eq_span_of_mem_minimalPrimes _ _ ha' hmin'
  have hπmem : π ∈ P.map (algebraMap R (Localization.AtPrime q)) :=
    hπ ▸ Ideal.mem_span_singleton_self π
  obtain ⟨⟨⟨p', hp'P⟩, t⟩, hpt⟩ :=
    (IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)).mp hπmem
  have hspan : P.map (algebraMap R (Localization.AtPrime q)) =
      Ideal.span {algebraMap R (Localization.AtPrime q) p'} := by
    rw [hπ]
    show Ideal.span {π} = Ideal.span {algebraMap R (Localization.AtPrime q) p'}
    rw [← hpt]
    exact (Ideal.span_singleton_mul_right_unit
      (IsLocalization.map_units (Localization.AtPrime q) t) π).symm
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian P : P.FG)
  have key : ∀ g ∈ G, ∃ t ∈ q.primeCompl, ∃ c, g * t = p' * c := by
    intro g hg
    have hgP : g ∈ P := hG ▸ Submodule.subset_span hg
    have hm : algebraMap R (Localization.AtPrime q) g ∈
        Ideal.span {algebraMap R (Localization.AtPrime q) p'} :=
      hspan ▸ Ideal.mem_map_of_mem _ hgP
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hm
    obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    change IsLocalization.mk' (Localization.AtPrime q) c t *
      algebraMap R (Localization.AtPrime q) p' = algebraMap R (Localization.AtPrime q) g at hz
    refine ⟨t, t.2, c, hinj ?_⟩
    rw [map_mul, map_mul, ← hz]
    calc IsLocalization.mk' (Localization.AtPrime q) c t * algebraMap R _ p' * algebraMap R _ ↑t
        = algebraMap R _ p' * (IsLocalization.mk' (Localization.AtPrime q) c t *
            algebraMap R _ ↑t) := by ring
      _ = algebraMap R _ p' * algebraMap R _ c := by rw [IsLocalization.mk'_spec]
  choose! T hT C hC using key
  refine ⟨p', hp'P, ∏ g ∈ G, T g, ?_, ?_⟩
  · exact (q.primeCompl.prod_mem fun g hg => hT g hg : (∏ g ∈ G, T g) ∈ q.primeCompl)
  · intro y hy
    rw [← hG] at hy
    induction hy using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem T (Finset.mem_coe.mp hg)
      have e : T g * r * g = r * (g * T g) := by ring
      rw [hr, e, hC g hg]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Ideal.add_mem _ hy hz
    | smul r y _ hy => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hy

theorem locallyPrincipal_map_away {R : Type u} [CommRing R] [IsDomain R] (x : R) (P : Ideal R)
    (H : ∀ q : Ideal R, q.IsPrime → x ∉ q → ∃ p ∈ P, ∃ s ∉ q, ∀ y ∈ P, s * y ∈ Ideal.span {p}) :
    ∀ N : Ideal (Localization.Away x), N.IsMaximal →
      ∃ p ∈ P.map (algebraMap R (Localization.Away x)), ∃ s ∉ N,
        ∀ y ∈ P.map (algebraMap R (Localization.Away x)), s * y ∈ Ideal.span {p} := by
  intro N hN
  have hq : (N.comap (algebraMap R (Localization.Away x))).IsPrime := hN.isPrime.comap _
  have hxq : x ∉ N.comap (algebraMap R (Localization.Away x)) := by
    intro h
    exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit x))
  obtain ⟨p, hp, s, hs, hsP⟩ := H _ hq hxq
  refine ⟨algebraMap R _ p, Ideal.mem_map_of_mem _ hp, algebraMap R _ s, hs, ?_⟩
  intro y hy
  obtain ⟨⟨⟨y0, hy0⟩, t⟩, hyt⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers x) (Localization.Away x)).mp hy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hsP y0 hy0)
  have ht := IsLocalization.map_units (Localization.Away x) t
  rw [Ideal.mem_span_singleton']
  refine ⟨algebraMap R _ c * ↑ht.unit⁻¹, ?_⟩
  have hy' : y = algebraMap R _ y0 * ↑ht.unit⁻¹ := by
    rw [Units.eq_mul_inv_iff_mul_eq]
    exact hyt
  rw [hy', mul_right_comm, ← map_mul, hc, map_mul, mul_assoc]

theorem hasFiniteFreeResolution_map {R : Type u} [CommRing R] [IsDomain R] (S : Submonoid R)
    (_hS : S ≤ nonZeroDivisors R) (A : Type u) [CommRing A] [Algebra R A] [IsLocalization S A]
    (P : Ideal R) {n : ℕ} (h : HasFiniteFreeResolution R n P) : HasFiniteFreeResolution A n (P.map (algebraMap R A)) := by
  have h1 := HasFiniteFreeResolution.of_isLocalizedModule S A (P.toLocalized' A S (Algebra.linearMap R A)) h
  have heq : P.localized' A S (Algebra.linearMap R A) = P.map (algebraMap R A) := by
    rw [Submodule.localized'_eq_span, Ideal.map]
    rfl
  exact HasFiniteFreeResolution.of_linearEquiv (LinearEquiv.ofEq _ _ heq) h1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum
