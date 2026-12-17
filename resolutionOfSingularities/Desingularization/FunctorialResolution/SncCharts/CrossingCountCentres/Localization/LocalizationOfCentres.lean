import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.CrossingCentre
import Desingularization.FunctorialResolution.SncCharts.Definitions
namespace Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.LocalizationOfCentres
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.ncard_minimalPrimes_localization {C D : Type u} [CommRing C] [CommRing D] [Algebra C D] (M : Submonoid C) [IsLocalization M D]
    (E : Ideal C) (P : Ideal D) [hP : P.IsPrime] :
    {p' | p' ∈ (E.map (algebraMap C D)).minimalPrimes ∧ p' ≤ P}.ncard =
      {p | p ∈ E.minimalPrimes ∧ p ≤ P.comap (algebraMap C D)}.ncard := by
  have hPd : Disjoint (M : Set C) (P.comap (algebraMap C D)) :=
    ((IsLocalization.isPrime_iff_isPrime_disjoint M D P).mp hP).2
  refine Set.ncard_congr (fun p' _ => p'.comap (algebraMap C D)) ?_ ?_ ?_
  · rintro p' ⟨hp', hle⟩
    rw [IsLocalization.minimalPrimes_map M D] at hp'
    exact ⟨hp', Ideal.comap_mono hle⟩
  · rintro a b - - hab
    rw [← IsLocalization.map_under M D a, ← IsLocalization.map_under M D b]
    exact congrArg (Ideal.map (algebraMap C D)) hab
  · rintro p ⟨hp, hle⟩
    have hpp : p.IsPrime := hp.1.1
    have hd : Disjoint (M : Set C) p := Set.disjoint_of_subset_right hle hPd
    refine ⟨p.map (algebraMap C D), ⟨?_, Ideal.map_le_iff_le_comap.2 hle⟩,
      IsLocalization.under_map_of_isPrime_disjoint M D hpp hd⟩
    rw [IsLocalization.minimalPrimes_map M D]
    show Ideal.under C (p.map (algebraMap C D)) ∈ E.minimalPrimes
    rw [IsLocalization.under_map_of_isPrime_disjoint M D hpp hd]
    exact hp

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_eq {C : Type u} [CommRing C] (E Q : Ideal C) [Q.IsPrime] :
    _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt E Q = {p | p ∈ E.minimalPrimes ∧ p ≤ Q}.ncard := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount
  have h := _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.ncard_minimalPrimes_localization (D := Localization.AtPrime Q) Q.primeCompl E (maximalIdeal (Localization.AtPrime Q))
  have hc : Ideal.comap (algebraMap C (Localization.AtPrime Q)) (maximalIdeal (Localization.AtPrime Q)) = Q :=
    IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime Q) Q
  rw [hc] at h
  rw [← h]
  congr 1
  ext p'
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun hp => ⟨hp, le_maximalIdeal hp.1.1.ne_top⟩, fun hp => hp.1⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_localization {C D : Type u} [CommRing C] [CommRing D] [Algebra C D] (M : Submonoid C) [IsLocalization M D]
    (E : Ideal C) (P : Ideal D) [P.IsPrime] :
    _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt (E.map (algebraMap C D)) P = _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt E (P.comap (algebraMap C D)) := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_eq, _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_eq, _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.ncard_minimalPrimes_localization M]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.center_eq_radical {C : Type u} [CommRing C] (E K : Ideal C) (s : ℕ)
    (hK : ∀ (Q : Ideal C) [Q.IsPrime], s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt E Q ↔ K ≤ Q) : _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.crossingCentre E s = K.radical := by
  rw [Ideal.radical_eq_sInf]
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.crossingCentre
  congr 1
  ext Q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hQ, h⟩
    exact ⟨(hK Q).1 h, hQ⟩
  · rintro ⟨h, hQ⟩
    exact ⟨hQ, (hK Q).2 h⟩

end

end Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.LocalizationOfCentres
