import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalizationQuasiExcellenceProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints

theorem nonempty_localization_atPrime_comap_ringEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (Q : Ideal S) [Q.IsPrime] :
    Nonempty (Localization.AtPrime (Q.comap (algebraMap R S)) ≃+* Localization.AtPrime Q) := by
  haveI := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M)
    (T := Localization.AtPrime Q) Q
  exact ⟨(IsLocalization.algEquiv (Q.comap (algebraMap R S)).primeCompl _
    (Localization.AtPrime Q)).toRingEquiv⟩

theorem isRegularLocalRing_localization_iff_comap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (Q : Ideal S) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) ↔
      IsRegularLocalRing (Localization.AtPrime (Q.comap (algebraMap R S))) := by
  obtain ⟨e⟩ := nonempty_localization_atPrime_comap_ringEquiv M Q
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.symm, fun _ => IsRegularLocalRing.of_ringEquiv e⟩

theorem isGRing_of_isLocalization (hT : CompletionRegularInvariantOfRingEquiv.{u}) {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (hA : IsGRing A) : IsGRing B := by
  intro P _
  obtain ⟨e⟩ := nonempty_localization_atPrime_comap_ringEquiv M P
  exact hT _ _ e (hA (P.comap (algebraMap A B)))

theorem exists_mul_algebraMap_mem_adjoin {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (M : Submonoid A) [IsLocalization M B]
    (s : Set C) (z : C) (hz : z ∈ Algebra.adjoin B s) :
    ∃ c ∈ Algebra.adjoin A s, ∃ m ∈ M, z * algebraMap A C m = c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, M.one_mem, by simp⟩
  | algebraMap b =>
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M b
    refine ⟨algebraMap A C a, Subalgebra.algebraMap_mem _ a, m, m.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B C m, IsScalarTower.algebraMap_apply A B C a, ← map_mul]
    exact congrArg _ h
  | add x y _ _ hx hy =>
    obtain ⟨c1, hc1, m1, hm1, e1⟩ := hx
    obtain ⟨c2, hc2, m2, hm2, e2⟩ := hy
    refine ⟨c1 * algebraMap A C m2 + c2 * algebraMap A C m1,
      add_mem (mul_mem hc1 (Subalgebra.algebraMap_mem _ _))
        (mul_mem hc2 (Subalgebra.algebraMap_mem _ _)),
      m1 * m2, M.mul_mem hm1 hm2, ?_⟩
    rw [← e1, ← e2, map_mul]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c1, hc1, m1, hm1, e1⟩ := hx
    obtain ⟨c2, hc2, m2, hm2, e2⟩ := hy
    refine ⟨c1 * c2, mul_mem hc1 hc2, m1 * m2, M.mul_mem hm1 hm2, ?_⟩
    rw [← e1, ← e2, map_mul]
    ring

theorem hasOpenRegularLocusOfFiniteType_of_isLocalization {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (hA : HasOpenRegularLocusOfFiniteType A) : HasOpenRegularLocusOfFiniteType B := by
  intro C _ _ hft
  letI : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨s, hs⟩ := hft.out
  let C₀ : Subalgebra A C := Algebra.adjoin A (s : Set C)
  haveI : Algebra.FiniteType A C₀ :=
    (Subalgebra.fg_iff_finiteType C₀).mp (Subalgebra.fg_adjoin_finset s)
  have hC := hA C₀
  let M' : Submonoid C₀ := M.map (algebraMap A C₀)
  haveI hloc : IsLocalization M' C := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, m, hm, rfl⟩
      show IsUnit (algebraMap B C (algebraMap A B m))
      exact (IsLocalization.map_units B ⟨m, hm⟩).map _
    · intro z
      have hz : z ∈ Algebra.adjoin B (s : Set C) := by rw [hs]; trivial
      obtain ⟨c, hc, m, hm, e⟩ := exists_mul_algebraMap_mem_adjoin M (s : Set C) z hz
      exact ⟨(⟨c, hc⟩, ⟨algebraMap A C₀ m, m, hm, rfl⟩), e⟩
    · intro x y h
      exact ⟨1, by rw [Subtype.val_injective h]⟩
  have hset : {Q : PrimeSpectrum C | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)} =
      (PrimeSpectrum.comap (algebraMap C₀ C)) ⁻¹'
        {P : PrimeSpectrum C₀ | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} := by
    ext Q
    exact isRegularLocalRing_localization_iff_comap M' Q.asIdeal
  rw [hset]
  exact hC.preimage (PrimeSpectrum.continuous_comap (algebraMap C₀ C))

theorem localizationPreservesQuasiExcellent_of_completionRegular (hT : CompletionRegularInvariantOfRingEquiv.{u}) : LocalizationPreservesQuasiExcellent.{u} := by
  intro A B _ _ _ M _ hA
  exact ⟨IsLocalization.isNoetherianRing M B hA.1, isGRing_of_isLocalization hT M hA.2.1,
    hasOpenRegularLocusOfFiniteType_of_isLocalization M hA.2.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints
