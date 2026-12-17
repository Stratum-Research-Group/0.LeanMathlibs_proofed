import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.CotangentLinearIndependentGenerators
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem isRegularLocalRing_localization_quotient_iff {A : Type*} [CommRing A] (I : Ideal A) (q : Ideal (A ⧸ I)) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      IsRegularLocalRing (Localization.AtPrime (q.comap (Ideal.Quotient.mk I)) ⧸
        I.map (algebraMap A (Localization.AtPrime (q.comap (Ideal.Quotient.mk I))))) := by
  set f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Localization.localRingHom (q.comap f) q f rfl) =
      (RingHom.ker f).map (algebraMap A (Localization.AtPrime (q.comap f))) :=
    IsLocalization.ker_map (M := (q.comap f).primeCompl)
      (S := Localization.AtPrime (q.comap f)) (Localization.AtPrime q) f
      (Submonoid.map_comap_eq_of_surjective (f := f) hf q.primeCompl)
  rw [Ideal.mk_ker] at hker
  let e := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (localRingHom_surjective f hf q))
  constructor
  · intro h; exact IsRegularLocalRing.of_ringEquiv e.symm
  · intro h; exact IsRegularLocalRing.of_ringEquiv e

theorem isRegularLocalRing_localization_quotient_iff_of_comap_eq {A : Type*} [CommRing A] (I : Ideal A) (P : Ideal A) [P.IsPrime]
    (q : Ideal (A ⧸ I)) [q.IsPrime] (hq : q.comap (Ideal.Quotient.mk I) = P) :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      IsRegularLocalRing (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))) := by
  subst hq; exact isRegularLocalRing_localization_quotient_iff I q

theorem isPrime_map_mk_and_comap_map_eq {A : Type*} [CommRing A] (I P : Ideal A) [P.IsPrime] (hIP : I ≤ P) :
    (P.map (Ideal.Quotient.mk I)).IsPrime ∧ (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P := by
  refine ⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIP), ?_⟩
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr hIP]

theorem exists_nhd_isRegularLocalRing_linearIndependentCotangent (R : Type u) [CommRing R] [IsNoetherianRing R] (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType R)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (p : Ideal A) [p.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) {k : ℕ} (g : Fin k → A)
    (hg : LinearIndependentCotangent (fun i => algebraMap A (Localization.AtPrime p) (g i))) :
    ∃ s ∉ p, ∀ (p' : Ideal A) [p'.IsPrime], s ∉ p' → (∀ i, g i ∈ p') →
      IsRegularLocalRing (Localization.AtPrime p') ∧
        LinearIndependentCotangent (fun i => algebraMap A (Localization.AtPrime p') (g i)) := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  haveI := hreg
  set I : Ideal A := Ideal.span (Set.range g) with hIdef
  have hgp : ∀ i, g i ∈ p := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).mp (hg.1 i)
  have hIp : I ≤ p := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgp i)
  have hImap : ∀ (P : Ideal A) [P.IsPrime], I.map (algebraMap A (Localization.AtPrime P)) =
      Ideal.span (Set.range fun i => algebraMap A (Localization.AtPrime P) (g i)) := by
    intro P _; rw [hIdef, Ideal.map_span, ← Set.range_comp]; rfl
  obtain ⟨_, ⟨s1, rfl⟩, hp1, hsub1⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show (⟨p, inferInstance⟩ : PrimeSpectrum A) ∈
        {Q : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)} from hreg) (hJ A)
  have hs1 : s1 ∉ p := hp1
  haveI : Algebra.FiniteType R (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I)
  obtain ⟨hq0, hq0c⟩ := isPrime_map_mk_and_comap_map_eq I p hIp
  have hregq0 : IsRegularLocalRing (Localization.AtPrime (p.map (Ideal.Quotient.mk I))) := by
    rw [isRegularLocalRing_localization_quotient_iff_of_comap_eq I p _ hq0c, hImap p]
    have hli := (linearIndependent_toCotangent_iff _ hg.1).mpr hg
    obtain ⟨_, h⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent _ hg.1 hli
    exact h
  obtain ⟨_, ⟨t', rfl⟩, hp2, hsub2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show (⟨p.map (Ideal.Quotient.mk I), hq0⟩ : PrimeSpectrum (A ⧸ I)) ∈
        {Q : PrimeSpectrum (A ⧸ I) | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)} from hregq0)
      (hJ (A ⧸ I))
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t'
  have ht : t ∉ p := fun h => hp2 (Ideal.mem_map_of_mem _ h)
  set C : Ideal A := Ideal.span {x | ∃ a : Fin k → A, ∑ i, a i * g i = 0 ∧ ∃ i, a i = x}
  have hCle : C.map (algebraMap A (Localization.AtPrime p)) ≤
      (Ideal.span (Set.range g)).map (algebraMap A (Localization.AtPrime p)) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨a, ha, i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, ← hIdef, hImap p]
    refine mem_span_of_sum_mul_eq_zero _ hg (fun i => algebraMap A _ (a i)) ?_ i
    simp only [← map_mul, ← map_sum, ha, map_zero]
  obtain ⟨s0, hs0p, hs0⟩ := exists_notMem_forall_mul_mem_span_of_map_le C g p hCle
  refine ⟨s0 * s1 * t, ?_, ?_⟩
  · intro h
    rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      exacts [hs0p h, hs1 h]
    · exact ht h
  intro p' _ hs hgp'
  have hs0' : s0 ∉ p' := fun h => hs (p'.mul_mem_right _ (p'.mul_mem_right _ h))
  have hs1' : s1 ∉ p' := fun h => hs (p'.mul_mem_right _ (p'.mul_mem_left _ h))
  have ht' : t ∉ p' := fun h => hs (p'.mul_mem_left _ h)
  have hIp' : I ≤ p' := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgp' i)
  have hreg' : IsRegularLocalRing (Localization.AtPrime p') :=
    hsub1 (show (⟨p', inferInstance⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen s1 from hs1')
  haveI := hreg'
  obtain ⟨hq', hq'c⟩ := isPrime_map_mk_and_comap_map_eq I p' hIp'
  have hregq' : IsRegularLocalRing (Localization.AtPrime (p'.map (Ideal.Quotient.mk I))) :=
    hsub2 (show (⟨p'.map (Ideal.Quotient.mk I), hq'⟩ : PrimeSpectrum (A ⧸ I)) ∈
      PrimeSpectrum.basicOpen (Ideal.Quotient.mk I t) from fun h => ht' (by
        have := Ideal.mem_comap.mpr h; rwa [hq'c] at this))
  have hquot' := (isRegularLocalRing_localization_quotient_iff_of_comap_eq I p' _ hq'c).mp hregq'
  rw [hImap p'] at hquot'
  set g' := fun i => algebraMap A (Localization.AtPrime p') (g i) with hg'def
  have hg'm : ∀ i, g' i ∈ maximalIdeal (Localization.AtPrime p') := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p' _).mpr (hgp' i)
  refine ⟨hreg', hg'm, fun r hr i => ?_⟩
  haveI := hquot'
  have hIm' : Ideal.span (Set.range g') ≤ maximalIdeal (Localization.AtPrime p') :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hg'm j)
  have hx := mem_maximalIdeal_mul_of_mem_sq _ hIm'
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)) hr
  obtain ⟨b, hb, hbx⟩ : ∃ b : Fin k → Localization.AtPrime p', (∀ j, b j ∈ maximalIdeal _) ∧
      ∑ j, b j * g' j = ∑ j, r j * g' j := by
    have hx' : ∑ j, r j * g' j ∈ maximalIdeal (Localization.AtPrime p') • Ideal.span (Set.range g') := by
      rw [Ideal.smul_eq_mul]; exact hx
    obtain ⟨a, ha, hax⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).mp hx'
    refine ⟨a, ha, ?_⟩
    rw [← hax, Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul]
  set c : Fin k → Localization.AtPrime p' := fun j => r j - b j with hcdef
  have hc : ∑ j, c j * g' j = 0 := by
    simp only [hcdef, sub_mul, Finset.sum_sub_distrib, hbx, sub_self]
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples p'.primeCompl Finset.univ c
  choose a' ha' using fun j => RingHom.mem_rangeS.mp (hu j (Finset.mem_univ j))
  have h0 : algebraMap A (Localization.AtPrime p') (∑ j, a' j * g j) = 0 := by
    simp only [map_sum, map_mul, ha', Algebra.smul_def, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ j, c j * algebraMap A (Localization.AtPrime p') (g j)) = 0 from hc, mul_zero]
  obtain ⟨w, hw⟩ := (IsLocalization.map_eq_zero_iff p'.primeCompl _ _).mp h0
  have hrel : ∑ j, ((w : A) * a' j) * g j = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum]; exact hw
  have hC : (w : A) * a' i ∈ C := Ideal.subset_span ⟨_, hrel, i, rfl⟩
  have h1 : s0 * ((w : A) * a' i) ∈ p' := hIp' (hs0 _ hC)
  have ha'i : a' i ∈ p' := by
    rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h | h
    · exact absurd h hs0'
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      · exact absurd h w.2
      · exact h
  have hci : c i ∈ maximalIdeal (Localization.AtPrime p') := by
    have h2 : algebraMap A (Localization.AtPrime p') (a' i) ∈ maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p' _).mpr ha'i
    rw [ha' i, Algebra.smul_def] at h2
    have hu' : IsUnit (algebraMap A (Localization.AtPrime p') u) := IsLocalization.map_units _ u
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp h2
  have hri : r i = c i + b i := by simp [hcdef]
  rw [hri]; exact Ideal.add_mem _ hci (hb i)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen
