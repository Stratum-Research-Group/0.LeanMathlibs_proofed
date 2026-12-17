import Mathlib
import Foliation.AllRanks.Global.Assembly.BoundaryNoSelfCrossingStatements
import ResolutionCharZero.Coordinates.SmoothRegular
import Desingularization.EtaleReducedness.RegularStalkOfSmooth

open AlgebraicGeometry CategoryTheory Foliation.Statement
open scoped Pointwise

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem isRegularLocalRing_of_smooth (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B] (hsm : Algebra.Smooth k B)
    (p : Ideal B) [hp : p.IsPrime] : IsRegularLocalRing (Localization.AtPrime p) := by
  haveI := hsm
  exact Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypotheses.isRegularLocalRing_of_smooth k B p

theorem mem_sq_of_mul_mem_sq {B : Type*} [CommRing B] {p : Ideal B} (hp : p.IsMaximal) {s z : B} (hs : s ∉ p) (hz : z ∈ p)
    (h : s * z ∈ p ^ 2) : z ∈ p ^ 2 := by
  obtain ⟨y, i, hi, hyi⟩ := hp.exists_inv hs
  have hz' : z = y * (s * z) + i * z := by
    calc z = z * (y * s + i) := by rw [hyi, mul_one]
      _ = y * (s * z) + i * z := by ring
  rw [hz']
  refine add_mem (Ideal.mul_mem_left _ _ h) ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul hi hz

theorem minimalPrime_unique_of_notMem_sq {B : Type*} [CommRing B] {p : Ideal B} (hp : p.IsMaximal)
    [IsRegularLocalRing (Localization.AtPrime p)] {z : B} (hz2 : z ∉ p ^ 2) {P : Ideal B} (hPp : P ≤ p)
    (hP : P ∈ (Ideal.span {z}).minimalPrimes) :
    P = (Ideal.span {algebraMap B (Localization.AtPrime p) z}).comap (algebraMap B (Localization.AtPrime p)) := by
  haveI : p.IsPrime := hp.isPrime
  set L := Localization.AtPrime p
  have hPpr : P.IsPrime := hP.1.1
  have hzP : z ∈ P := hP.1.2 (Ideal.mem_span_singleton_self z)
  have hzp : z ∈ p := hPp hzP
  have hm : algebraMap B L z ∈ IsLocalRing.maximalIdeal L :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L p z).mpr hzp
  have hm2 : algebraMap B L z ∉ IsLocalRing.maximalIdeal L ^ 2 := by
    intro h2
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p L, ← Ideal.map_pow] at h2
    obtain ⟨⟨a, t⟩, ha⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl L).mp h2
    have h3 : algebraMap B L (t * z) = algebraMap B L a := by
      rw [map_mul, mul_comm]; exact ha
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl L).mp h3
    have hct : (c : B) * t ∉ p := p.primeCompl.mul_mem c.2 t.2
    apply hz2
    refine mem_sq_of_mul_mem_sq hp hct hzp ?_
    have : (c : B) * t * z = c * a := by rw [mul_assoc]; exact hc
    rw [this]
    exact Ideal.mul_mem_left _ _ a.2
  haveI : IsRegularLocalRing (L ⧸ Ideal.span {algebraMap B L z}) :=
    IsRegularLocalRing.quotient_span_singleton hm hm2
  haveI : IsDomain (L ⧸ Ideal.span {algebraMap B L z}) := IsRegularLocalRing.isDomain _
  have hprime : (Ideal.span {algebraMap B L z}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  set Q := (Ideal.span {algebraMap B L z}).comap (algebraMap B L)
  have hQpr : Q.IsPrime := Ideal.IsPrime.comap _
  have hzQ : z ∈ Q := Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _)
  have hdisj : Disjoint (p.primeCompl : Set B) P := by
    rw [Set.disjoint_left]
    intro b hb hbP
    exact hb (hPp hbP)
  have hQP : Q ≤ P := by
    have hcm := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl L hPpr hdisj
    rw [← hcm]
    apply Ideal.comap_mono
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hzP
  have hPQ : P ≤ Q := hP.2 ⟨hQpr, (Ideal.span_singleton_le_iff_mem _).mpr hzQ⟩ hQP
  exact le_antisymm hPQ hQP

theorem boundaryLocus_saturated_of_transitive {B : Type*} [CommRing B] {G : Type*} [Group G] [Finite G] [MulSemiringAction G B] {r : ℕ}
    {x : Fin r → B} (hT3 : BoundaryIdealsInvariant (G := G) x) {P P' : Ideal B} (hP : P.IsPrime) (hP' : P'.IsPrime)
    (h : P.comap (FixedPoints.subring B G).subtype = P'.comap (FixedPoints.subring B G).subtype)
    (j : Fin r) (hj : x j ∈ P) : x j ∈ P' := by
  haveI := hP
  haveI := hP'
  haveI : Algebra.IsInvariant (FixedPoints.subring B G) B G := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (FixedPoints.subring B G) B G P P' h
  have hgx : g • x j ∈ P' := by
    rw [hg]
    exact Ideal.smul_mem_pointwise_smul g (x j) P hj
  have hspan : Ideal.span {x j} ≤ P' := by
    rw [← hT3 g j]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hgx
  exact hspan (Ideal.mem_span_singleton_self _)

theorem isSncAt_notMem_sq {B : Type*} [CommRing B] {r : ℕ} {x : Fin r → B} {p : Ideal B} (hp : p.IsMaximal)
    (h : IsSncAt x p) (j : Fin r) : x j ∉ p ^ 2 := by
  intro hsq
  have hmem : x j ∈ p := Ideal.pow_le_self two_ne_zero hsq
  have hsum : ∑ l, (Pi.single j (1 : B) : Fin r → B) l * x l = x j := by
    simp [Pi.single_apply]
  have h1 := h (Pi.single j 1) (fun l hl => by
      by_cases hlj : l = j
      · subst hlj; exact absurd hmem hl
      · simp [Pi.single_apply, hlj]) (by rw [hsum]; exact hsq) j
  simp only [Pi.single_eq_same] at h1
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem isSncAt_no_relation {B : Type*} [CommRing B] {r : ℕ} {x : Fin r → B} {p : Ideal B}
    (h : IsSncAt x p) {j j' : Fin r} (hjj : j ≠ j') (hj : x j ∈ p) (hj' : x j' ∈ p) {s a : B}
    (hs : s ∉ p) (hrel : s * x j = a * x j') : False := by
  have hsum : ∑ l, (Pi.single j s - Pi.single j' a : Fin r → B) l * x l = s * x j - a * x j' := by
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have h1 := h (Pi.single j s - Pi.single j' a) (fun l hl => by
      have hlj : l ≠ j := fun e => hl (e ▸ hj)
      have hlj' : l ≠ j' := fun e => hl (e ▸ hj')
      simp [Pi.single_apply, hlj, hlj'])
    (by rw [hsum, hrel, sub_self]; exact zero_mem _) j
  simp [Pi.single_eq_of_ne hjj] at h1
  exact hs h1

theorem boundaryBranchesNoSelfCrossing : BoundaryBranchesNoSelfCrossing.{u} := by
  intro k _ B _ _ _ G _ _ _ hsm _ r x hsnc hT3 p P P' hp hPp hP'p j j' hPm hP'm hc
  haveI : p.IsPrime := hp.isPrime
  haveI : IsRegularLocalRing (Localization.AtPrime p) := isRegularLocalRing_of_smooth k B hsm p
  have hPpr : P.IsPrime := hPm.1.1
  have hP'pr : P'.IsPrime := hP'm.1.1
  have hxjP : x j ∈ P := hPm.1.2 (Ideal.mem_span_singleton_self _)
  have hxjP' : x j ∈ P' := boundaryLocus_saturated_of_transitive hT3 hPpr hP'pr hc j hxjP
  have hxj'P' : x j' ∈ P' := hP'm.1.2 (Ideal.mem_span_singleton_self _)
  have hP'eq := minimalPrime_unique_of_notMem_sq hp (isSncAt_notMem_sq hp (hsnc p hp) j') hP'p hP'm
  have hPeq := minimalPrime_unique_of_notMem_sq hp (isSncAt_notMem_sq hp (hsnc p hp) j) hPp hPm
  have hjj : j = j' := by
    by_contra hne
    rw [hP'eq, Ideal.mem_comap, Ideal.mem_span_singleton'] at hxjP'
    obtain ⟨c, hc'⟩ := hxjP'
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
    dsimp only at hc'
    have h1 : algebraMap B (Localization.AtPrime p) (x j * t) =
        algebraMap B (Localization.AtPrime p) (b * x j') := by
      rw [map_mul, map_mul, ← hc', ← IsLocalization.mk'_spec (Localization.AtPrime p) b t]
      ring
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)).mp h1
    have hut : (u : B) * t ∉ p := p.primeCompl.mul_mem u.2 t.2
    exact isSncAt_no_relation (hsnc p hp) hne (hPp hxjP) (hP'p hxj'P') (a := (u : B) * b) hut
      (by linear_combination hu)
  subst hjj
  exact ⟨hPeq.trans hP'eq.symm, rfl⟩

theorem comap_fixedPoints_eq_of_openImmersion {B : Type u} [CommRing B] {G : Type u} [Group G] [MulSemiringAction G B]
    {W : Scheme.{u}} (e : Spec (.of (FixedPoints.subring B G)) ⟶ W) (he : IsOpenImmersion e) (Q Q' : Spec (.of B))
    (h : (Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) ≫ e) Q =
      (Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) ≫ e) Q') :
    Q.asIdeal.comap (FixedPoints.subring B G).subtype = Q'.asIdeal.comap (FixedPoints.subring B G).subtype := by
  haveI := he
  have hinj := (Scheme.Hom.isOpenEmbedding e).injective
  have h2 : Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) Q =
      Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) Q' := hinj (by simpa using h)
  exact congrArg PrimeSpectrum.asIdeal h2

theorem boundaryBranchesNoSelfCrossingOnScheme : BoundaryBranchesNoSelfCrossingOnScheme.{u} := by
  intro k _ B _ _ _ G _ _ _ hsm hft W e he r x hsnc hT3 p Q Q' hp hQ hQ' j j' hm hm' h
  have hc := comap_fixedPoints_eq_of_openImmersion e he Q Q' h
  obtain ⟨h1, h2⟩ := boundaryBranchesNoSelfCrossing k B G hsm hft r x hsnc hT3 p Q.asIdeal Q'.asIdeal hp hQ hQ' j j' hm hm' hc
  exact ⟨PrimeSpectrum.ext h1, h2⟩

theorem boundaryLociSaturated : BoundaryLociSaturated.{u} := by
  intro B _ G _ _ _ W e he r x hT3 Q Q' h j
  have hc := comap_fixedPoints_eq_of_openImmersion e he Q Q' h
  exact ⟨boundaryLocus_saturated_of_transitive hT3 Q.isPrime Q'.isPrime hc j, boundaryLocus_saturated_of_transitive hT3 Q'.isPrime Q.isPrime hc.symm j⟩

end Foliation.AllRanks.Global.Assembly
