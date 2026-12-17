import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalTilt
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace PBasisLocalization

open IsLocalRing

section

variable {S : Type*} [CommRing S]

theorem isPrime_map_quotient_mk {I P : Ideal S} [P.IsPrime] (hIP : I ≤ P) : (P.map (Ideal.Quotient.mk I)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

theorem algebraMapSubmonoid_primeCompl_quotient {I P : Ideal S} [P.IsPrime] [(P.map (Ideal.Quotient.mk I)).IsPrime] (hIP : I ≤ P) :
    Algebra.algebraMapSubmonoid (S ⧸ I) P.primeCompl = (P.map (Ideal.Quotient.mk I)).primeCompl := by
  ext z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  constructor
  · rintro ⟨y, hy, hyz⟩ hz
    apply hy
    rw [Ideal.Quotient.algebraMap_eq] at hyz
    rw [← hyz] at hz
    exact (Ideal.mem_quotient_iff_mem hIP).1 hz
  · intro hz
    exact ⟨z, fun h => hz ((Ideal.mem_quotient_iff_mem hIP).2 h), rfl⟩

theorem isLocalization_atPrime_quotient {I P : Ideal S} [P.IsPrime] [(P.map (Ideal.Quotient.mk I)).IsPrime] (hIP : I ≤ P) (L : Type*) [CommRing L] [Algebra S L]
    [IsLocalization.AtPrime L P] :
    IsLocalization.AtPrime (L ⧸ I.map (algebraMap S L)) (P.map (Ideal.Quotient.mk I)) := by
  have h := (inferInstance :
    IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ I) P.primeCompl) (L ⧸ I.map (algebraMap S L)))
  rw [algebraMapSubmonoid_primeCompl_quotient hIP] at h
  exact h

theorem height_map_mk_span_add_one [IsNoetherianRing S] {f : S} (hf : f ∈ nonZeroDivisors S) (P : Ideal S) [P.IsPrime]
    (hfP : f ∈ P) :
    ((P.map (Ideal.Quotient.mk (Ideal.span {f}))).height : WithBot ℕ∞) + 1 = P.height := by
  have hIP : Ideal.span {f} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hfP
  have := isPrime_map_quotient_mk hIP
  let L := Localization.AtPrime P
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  haveI := isLocalization_atPrime_quotient hIP L
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height (P.map (Ideal.Quotient.mk (Ideal.span {f})))
    (L ⧸ (Ideal.span {f}).map (algebraMap S L))
  have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height P L
  have hmap : (Ideal.span {f}).map (algebraMap S L) = Ideal.span {algebraMap S L f} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hreg : algebraMap S L f ∈ nonZeroDivisors L :=
    IsLocalization.map_nonZeroDivisors_le P.primeCompl L ⟨f, hf, rfl⟩
  have hmem : algebraMap S L f ∈ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hfP
  have h3 := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors hreg
    (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := L)) hmem
  rw [← h2, ← h3, ← h1, ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hmap)]

end

section

variable {S T : Type*} [CommRing S] [CommRing T] {I : Ideal S} {J : Ideal T}

def correspondingIdeal (e : S ⧸ I ≃+* T ⧸ J) (P : Ideal S) : Ideal T :=
  ((P.map (Ideal.Quotient.mk I)).comap (e.symm : T ⧸ J →+* S ⧸ I)).comap (Ideal.Quotient.mk J)

theorem mem_correspondingIdeal (e : S ⧸ I ≃+* T ⧸ J) (P : Ideal S) (y : T) :
    y ∈ correspondingIdeal e P ↔ e.symm (Ideal.Quotient.mk J y) ∈ P.map (Ideal.Quotient.mk I) := Iff.rfl

theorem isPrime_correspondingIdeal (e : S ⧸ I ≃+* T ⧸ J) (P : Ideal S) [P.IsPrime] (hIP : I ≤ P) : (correspondingIdeal e P).IsPrime := by
  have := isPrime_map_quotient_mk hIP
  unfold correspondingIdeal
  exact Ideal.comap_isPrime _ _

theorem le_correspondingIdeal (e : S ⧸ I ≃+* T ⧸ J) (P : Ideal S) : J ≤ correspondingIdeal e P := fun y hy => by
  rw [mem_correspondingIdeal, Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]; exact zero_mem _

theorem map_correspondingIdeal (e : S ⧸ I ≃+* T ⧸ J) (P : Ideal S) :
    (correspondingIdeal e P).map (Ideal.Quotient.mk J) = (P.map (Ideal.Quotient.mk I)).comap (e.symm : T ⧸ J →+* S ⧸ I) :=
  Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _

theorem height_map_correspondingIdeal (e : S ⧸ I ≃+* T ⧸ J) (P : Ideal S) :
    ((correspondingIdeal e P).map (Ideal.Quotient.mk J)).height = (P.map (Ideal.Quotient.mk I)).height := by
  rw [map_correspondingIdeal]; exact RingEquiv.height_comap e.symm _

theorem height_correspondingIdeal [IsNoetherianRing S] [IsNoetherianRing T] {f : S} {f' : T} (hf : f ∈ nonZeroDivisors S)
    (hf' : f' ∈ nonZeroDivisors T) (e : S ⧸ Ideal.span {f} ≃+* T ⧸ Ideal.span {f'}) (P : Ideal S) [P.IsPrime]
    (hfP : f ∈ P) : (correspondingIdeal e P).height = P.height := by
  have hIP : Ideal.span {f} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hfP
  haveI := isPrime_correspondingIdeal e P hIP
  have h1 := height_map_mk_span_add_one hf P hfP
  have h2 := height_map_mk_span_add_one hf' (correspondingIdeal e P) (le_correspondingIdeal e P (Ideal.mem_span_singleton_self f'))
  rw [height_map_correspondingIdeal] at h2
  have h3 : ((correspondingIdeal e P).height : WithBot ℕ∞) = P.height := by rw [← h1, ← h2]
  exact_mod_cast h3

end

end PBasisLocalization
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
