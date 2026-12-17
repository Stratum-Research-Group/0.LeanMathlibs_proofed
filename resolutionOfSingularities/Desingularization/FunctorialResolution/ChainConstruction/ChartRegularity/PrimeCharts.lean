import Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.IntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes

theorem one_not_mem_primeSpectrum {R : Type*} [CommRing R] (P : PrimeSpectrum R) : (1 : R) ∉ P.asIdeal := by
  exact fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)

theorem normalizedBlowupRegularOver_map_away {A₁ : Type u} [CommRing A₁] (t₁ : A₁) (JS : Ideal A₁) (u₁ : A₁) (hreg : NormalizedBlowupRegularOver JS t₁) :
    NormalizedBlowupRegularOver (JS.map (algebraMap A₁ (Localization.Away u₁))) (algebraMap A₁ (Localization.Away u₁) t₁) := by
  intro j hj Q htQ
  obtain ⟨⟨⟨a, ha⟩, ⟨m, hm⟩⟩, hjm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u₁) (Localization.Away u₁)).mp hj
  simp only at hjm
  have hb : algebraMap A₁ (Localization.Away u₁) a ∈ JS.map (algebraMap A₁ (Localization.Away u₁)) :=
    Ideal.mem_map_of_mem _ ha
  have hunit : IsUnit (algebraMap A₁ (Localization.Away u₁) m) :=
    IsLocalization.map_units (Localization.Away u₁) (⟨m, hm⟩ : Submonoid.powers u₁)
  have hx : (⟨_, Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem
      (JS.map (algebraMap A₁ (Localization.Away u₁))) j hb⟩ :
      normalizedBlowupChart (JS.map (algebraMap A₁ (Localization.Away u₁))) j) ∉ Q.asIdeal := by
    have heq : (⟨_, Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem
        (JS.map (algebraMap A₁ (Localization.Away u₁))) j hb⟩ :
        normalizedBlowupChart (JS.map (algebraMap A₁ (Localization.Away u₁))) j) =
        algebraMap (Localization.Away u₁) _ (algebraMap A₁ (Localization.Away u₁) m) := by
      apply Subtype.ext
      change algebraMap (Localization.Away u₁) (Localization.Away j) (algebraMap A₁ (Localization.Away u₁) a) *
          IsLocalization.Away.invSelf j =
        algebraMap (Localization.Away u₁) (Localization.Away j) (algebraMap A₁ (Localization.Away u₁) m)
      rw [← hjm, map_mul, mul_comm (algebraMap (Localization.Away u₁) (Localization.Away j) j), mul_assoc,
        IsLocalization.Away.mul_invSelf, mul_one]
    rw [heq]
    exact fun hmem => Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hunit.map _))
  obtain ⟨Q', hQ', hreg'⟩ := exists_prime_on_overlap (JS.map (algebraMap A₁ (Localization.Away u₁))) hj hb Q hx
  exact hreg' (regular_chart_of_localization u₁ JS a t₁ (hreg a ha) Q' (hQ' _ htQ))

theorem exists_prime_chart_integralClosure_of_span {S : Type u} [CommRing S] (J : Ideal S) (t : S) (j : S) (hj : j ∈ Ideal.span (integralClosureOfIdeal J))
    (Q : PrimeSpectrum (normalizedBlowupChart (Ideal.span (integralClosureOfIdeal J)) j))
    (htQ : algebraMap S _ t ∈ Q.asIdeal) :
    ∃ y ∈ integralClosureOfIdeal J, ∃ Q₁ : PrimeSpectrum (normalizedBlowupChart (Ideal.span (integralClosureOfIdeal J)) y), algebraMap S _ t ∈ Q₁.asIdeal ∧
      (IsRegularLocalRing (Localization.AtPrime Q₁.asIdeal) → IsRegularLocalRing (Localization.AtPrime Q.asIdeal)) := by
  obtain ⟨y, hy, hyQ⟩ := exists_generator_not_mem (integralClosureOfIdeal J) j hj Q.asIdeal
    (one_not_mem_primeSpectrum Q)
  obtain ⟨Q₁, hQ₁, hreg⟩ := exists_prime_on_overlap (Ideal.span (integralClosureOfIdeal J)) hj
    (Ideal.subset_span hy) Q hyQ
  exact ⟨y, hy, Q₁, hQ₁ _ htQ, hreg⟩

theorem exists_prime_chart_of_integralClosure_generator {S : Type u} [CommRing S] (J : Ideal S) (t : S) (y : S) (hy : y ∈ integralClosureOfIdeal J)
    (Q₁ : PrimeSpectrum (normalizedBlowupChart (Ideal.span (integralClosureOfIdeal J)) y)) (htQ : algebraMap S _ t ∈ Q₁.asIdeal) :
    ∃ x ∈ J, ∃ Q₂ : PrimeSpectrum (normalizedBlowupChart (Ideal.span (integralClosureOfIdeal J)) x), algebraMap S _ t ∈ Q₂.asIdeal ∧
      (IsRegularLocalRing (Localization.AtPrime Q₂.asIdeal) → IsRegularLocalRing (Localization.AtPrime Q₁.asIdeal)) := by
  have hJI : J ≤ Ideal.span (integralClosureOfIdeal J) := fun z hz =>
    Ideal.subset_span (mem_integralClosureIdeal_self J z hz)
  obtain ⟨x, hx, hxQ⟩ := exists_mem_not_mem_of_integralClosure J (Ideal.span (integralClosureOfIdeal J)) hJI y hy
    Q₁.asIdeal (one_not_mem_primeSpectrum Q₁)
  obtain ⟨Q₂, hQ₂, hreg⟩ := exists_prime_on_overlap (Ideal.span (integralClosureOfIdeal J)) (Ideal.subset_span hy)
    (hJI hx) Q₁ hxQ
  exact ⟨x, hx, Q₂, hQ₂ _ htQ, hreg⟩

theorem exists_prime_of_subalgebra_eq {S L : Type u} [CommRing S] [CommRing L] [Algebra S L] (C₁ C₂ : Subalgebra S L) (h : C₁ = C₂)
    (t : S) (Q₂ : PrimeSpectrum C₁) (htQ : algebraMap S _ t ∈ Q₂.asIdeal) :
    ∃ Q₃ : PrimeSpectrum C₂, algebraMap S _ t ∈ Q₃.asIdeal ∧
      (IsRegularLocalRing (Localization.AtPrime Q₃.asIdeal) → IsRegularLocalRing (Localization.AtPrime Q₂.asIdeal)) := by
  subst h
  exact ⟨Q₂, htQ, id⟩

theorem exists_prime_chart_of_span_integralClosure {S : Type u} [CommRing S] (J : Ideal S) (t : S) (x : S)
    (Q₂ : PrimeSpectrum (normalizedBlowupChart (Ideal.span (integralClosureOfIdeal J)) x)) (htQ : algebraMap S _ t ∈ Q₂.asIdeal) :
    ∃ Q₃ : PrimeSpectrum (normalizedBlowupChart J x), algebraMap S _ t ∈ Q₃.asIdeal ∧
      (IsRegularLocalRing (Localization.AtPrime Q₃.asIdeal) → IsRegularLocalRing (Localization.AtPrime Q₂.asIdeal)) := by
  exact exists_prime_of_subalgebra_eq _ _ (normalizedBlowupChart_integralClosure_eq J x) t Q₂ htQ

theorem normalizedBlowupRegularOver_integralClosure {S : Type u} [CommRing S] (J : Ideal S) (t : S) (h : NormalizedBlowupRegularOver J t) :
    NormalizedBlowupRegularOver (Ideal.span (integralClosureOfIdeal J)) t := by
  intro j hj Q htQ
  obtain ⟨y, hy, Q₁, htQ₁, h₁⟩ := exists_prime_chart_integralClosure_of_span J t j hj Q htQ
  obtain ⟨x, hx, Q₂, htQ₂, h₂⟩ := exists_prime_chart_of_integralClosure_generator J t y hy Q₁ htQ₁
  obtain ⟨Q₃, htQ₃, h₃⟩ := exists_prime_chart_of_span_integralClosure J t x Q₂ htQ₂
  exact h₁ (h₂ (h₃ (h x hx Q₃ htQ₃)))

theorem normalizedBlowupRegularOverIntegralClosure : NormalizedBlowupRegularOverIntegralClosure.{u} := by
  intro A₁ _ t₁ JS N u₁ _ _ _ _ h
  exact normalizedBlowupRegularOver_integralClosure _ _ (normalizedBlowupRegularOver_map_away t₁ JS u₁ h)

end Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity
