import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GradedLocalizationAt
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

attribute [local instance] algebraLocalizationAt

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {B : Subalgebra k K} (q0 q : Ideal B)

noncomputable def quotientToLocalizationQuotient : B ⧸ q0 →+* localizationAt B q ⧸ q0.map (algebraMap B (localizationAt B q)) :=
  Ideal.Quotient.lift q0 ((Ideal.Quotient.mk _).comp (algebraMap B (localizationAt B q)))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha))

theorem quotientToLocalizationQuotient_mk (a : B) : quotientToLocalizationQuotient q0 q (Ideal.Quotient.mk q0 a) =
    Ideal.Quotient.mk _ (algebraMap B (localizationAt B q) a) := rfl

theorem isLocalization_quotientToLocalizationQuotient [q0.IsPrime] [hq : q.IsPrime] (hle : q0 ≤ q) :
    letI := (quotientToLocalizationQuotient q0 q).toAlgebra
    haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
    IsLocalization (q.map (Ideal.Quotient.mk q0)).primeCompl (localizationAt B q ⧸ q0.map (algebraMap B (localizationAt B q))) := by
  letI := (quotientToLocalizationQuotient q0 q).toAlgebra
  haveI := isLocalization_localizationAt B q
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
  have hmem : ∀ a : B, Ideal.Quotient.mk q0 a ∈ (q.map (Ideal.Quotient.mk q0)).primeCompl ↔ a ∉ q := fun a => by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_quotient_iff_mem hle]
  have hdq : Disjoint (q.primeCompl : Set B) q0 := Set.disjoint_left.2 fun a ha ha' => ha (hle ha')
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∉ q := (hmem a).1 hx
    exact (IsLocalization.map_units (localizationAt B q) (⟨a, ha⟩ : q.primeCompl)).map (Ideal.Quotient.mk _)
  · intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.surj q.primeCompl r
    refine ⟨(Ideal.Quotient.mk q0 a, ⟨Ideal.Quotient.mk q0 s, (hmem s).2 s.2⟩), ?_⟩
    change Ideal.Quotient.mk _ r * quotientToLocalizationQuotient q0 q (Ideal.Quotient.mk q0 s) = quotientToLocalizationQuotient q0 q (Ideal.Quotient.mk q0 a)
    rw [quotientToLocalizationQuotient_mk, quotientToLocalizationQuotient_mk, ← map_mul, hr]
  · intro x y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change quotientToLocalizationQuotient q0 q (Ideal.Quotient.mk q0 a) = quotientToLocalizationQuotient q0 q (Ideal.Quotient.mk q0 b) at h
    rw [quotientToLocalizationQuotient_mk, quotientToLocalizationQuotient_mk, Ideal.Quotient.eq, ← map_sub] at h
    have e := IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (localizationAt B q) (I := q0) ‹_› hdq
    have hab : a - b ∈ q0 := by rw [← e]; exact h
    refine ⟨1, ?_⟩
    rw [Ideal.Quotient.eq.2 hab]

theorem isRegularLocalRing_localizationAt_quotient_of_isRegularLocalRing [q0.IsPrime] [q.IsPrime] (hle : q0 ≤ q)
    (h : haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
      IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk q0)))) :
    IsRegularLocalRing (localizationAt B q ⧸ q0.map (algebraMap B (localizationAt B q))) := by
  letI := (quotientToLocalizationQuotient q0 q).toAlgebra
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
  haveI := isLocalization_quotientToLocalizationQuotient q0 q hle
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (q.map (Ideal.Quotient.mk q0)).primeCompl
    (Localization.AtPrime (q.map (Ideal.Quotient.mk q0))) (localizationAt B q ⧸ q0.map (algebraMap B (localizationAt B q)))).toRingEquiv

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
