import Desingularization.FunctorialResolution.ChainConstruction.ValuativeChartConditions
import Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.LocalizationMaps
import Desingularization.FunctorialResolution.NormalizedBlowupOverlaps.ChartsAgree
import Desingularization.FunctorialResolution.BlowupChartTransport.RingEquivalences
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes

theorem isRegularLocalRing_comap_localization_iff {C D : Type*} [CommRing C] [CommRing D] [Algebra C D] (M : Submonoid C) [IsLocalization M D]
    (q : Ideal D) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap C D))) ↔
      IsRegularLocalRing (Localization.AtPrime q) := by
  haveI : IsLocalization.AtPrime (Localization.AtPrime q) (q.comap (algebraMap C D)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime q) q
  let e := IsLocalization.algEquiv (q.comap (algebraMap C D)).primeCompl
    (Localization.AtPrime (q.comap (algebraMap C D))) (Localization.AtPrime q)
  exact ⟨fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.toRingEquiv,
    fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.toRingEquiv.symm⟩

theorem isRegularLocalRing_of_ringEquiv {C D : Type*} [CommRing C] [CommRing D] (e : C ≃+* D) (q : Ideal D) [q.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (q.comap e))) : IsRegularLocalRing (Localization.AtPrime q) := by
  have H : Submonoid.map e.toMonoidHom (q.comap e).primeCompl = q.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, by simp⟩
      simpa [Ideal.primeCompl, Ideal.mem_comap] using hx
  exact @IsRegularLocalRing.of_ringEquiv _ _ h _ _ (IsLocalization.ringEquivOfRingEquiv _ _ e H)

theorem isRegularLocalRing_congr {C : Type*} [CommRing C] {P P' : Ideal C} [P.IsPrime] [P'.IsPrime] (h : P = P')
    (hr : IsRegularLocalRing (Localization.AtPrime P)) : IsRegularLocalRing (Localization.AtPrime P') := by
  subst h
  exact hr

theorem exists_prime_of_away_equiv {R₀ C C' : Type u} [CommRing R₀] [CommRing C] [CommRing C'] [Algebra R₀ C] [Algebra R₀ C']
    (x : C) (x' : C') (Φ : Localization.Away x ≃ₐ[R₀] Localization.Away x') (Q : PrimeSpectrum C)
    (hx : x ∉ Q.asIdeal) :
    ∃ Q' : PrimeSpectrum C', (∀ r : R₀, algebraMap R₀ C r ∈ Q.asIdeal → algebraMap R₀ C' r ∈ Q'.asIdeal) ∧
      (IsRegularLocalRing (Localization.AtPrime Q'.asIdeal) → IsRegularLocalRing (Localization.AtPrime Q.asIdeal)) := by
  have hdisj : Disjoint (Submonoid.powers x : Set C) Q.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem x Q.isPrime.isRadical).mpr hx
  let P : Ideal (Localization.Away x) := Q.asIdeal.map (algebraMap C (Localization.Away x))
  haveI hPp : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) _ Q.asIdeal Q.isPrime hdisj
  let e : Localization.Away x' ≃+* Localization.Away x := Φ.symm.toRingEquiv
  let P' : Ideal (Localization.Away x') := P.comap e
  haveI : P'.IsPrime := Ideal.comap_isPrime e P
  refine ⟨⟨P'.comap (algebraMap C' (Localization.Away x')), Ideal.comap_isPrime _ _⟩, ?_, ?_⟩
  · intro r hr
    show e (algebraMap C' (Localization.Away x') (algebraMap R₀ C' r)) ∈ P
    rw [← IsScalarTower.algebraMap_apply]
    have hc : e (algebraMap R₀ (Localization.Away x') r) = algebraMap R₀ (Localization.Away x) r :=
      Φ.symm.commutes r
    rw [hc, IsScalarTower.algebraMap_apply R₀ C (Localization.Away x)]
    exact Ideal.mem_map_of_mem _ hr
  · intro hreg
    have h1 : IsRegularLocalRing (Localization.AtPrime P') :=
      (isRegularLocalRing_comap_localization_iff (Submonoid.powers x') P').mp hreg
    have h2 : IsRegularLocalRing (Localization.AtPrime P) := isRegularLocalRing_of_ringEquiv e P h1
    have h3 := (isRegularLocalRing_comap_localization_iff (Submonoid.powers x) P).mpr h2
    exact isRegularLocalRing_congr
      (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) _ Q.isPrime hdisj) h3

theorem exists_prime_on_overlap {R₀ : Type u} [CommRing R₀] (I : Ideal R₀) {a b : R₀} (ha : a ∈ I) (hb : b ∈ I)
    (Q : PrimeSpectrum (normalizedBlowupChart I a))
    (hx : (⟨_, Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem I a hb⟩ : normalizedBlowupChart I a) ∉ Q.asIdeal) :
    ∃ Q' : PrimeSpectrum (normalizedBlowupChart I b),
      (∀ r : R₀, algebraMap R₀ (normalizedBlowupChart I a) r ∈ Q.asIdeal → algebraMap R₀ (normalizedBlowupChart I b) r ∈ Q'.asIdeal) ∧
      (IsRegularLocalRing (Localization.AtPrime Q'.asIdeal) → IsRegularLocalRing (Localization.AtPrime Q.asIdeal)) := by
  let D := Localization.Away (a * b)
  letI : Algebra (Localization.Away a) D :=
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away a) (P := D) a b).toAlgebra
  haveI : IsScalarTower R₀ (Localization.Away a) D := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away a) (P := D) a b r).symm
  obtain ⟨Φ₁⟩ := NormalizedBlowupOverlaps.nonempty_algEquiv_overlapAlgebra I a b ha hb D
    ⟨_, BlowupChartLocalizationMaps.mem_blowupChart_of_mem I a hb⟩ rfl
  haveI : IsLocalization.Away (b * a) D := by
    show IsLocalization (Submonoid.powers (b * a)) (Localization.Away (a * b))
    rw [mul_comm b a]
    infer_instance
  letI : Algebra (Localization.Away b) D :=
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away b) (P := D) b a).toAlgebra
  haveI : IsScalarTower R₀ (Localization.Away b) D := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away b) (P := D) b a r).symm
  obtain ⟨Φ₂⟩ := NormalizedBlowupOverlaps.nonempty_algEquiv_overlapAlgebra I b a hb ha D
    ⟨_, BlowupChartLocalizationMaps.mem_blowupChart_of_mem I b ha⟩ rfl
  let Φ := (Φ₁.trans (Subalgebra.equivOfEq _ _
    (NormalizedBlowupOverlaps.overlapAlgebra_comm I a b D))).trans Φ₂.symm
  exact exists_prime_of_away_equiv (C := normalizedBlowupChart I a) (C' := normalizedBlowupChart I b)
    _ _ Φ Q hx

section

variable {R₀ R₀' : Type u} [CommRing R₀] [CommRing R₀'] [Algebra R₀ R₀'] (s : R₀) [IsLocalization.Away s R₀']
  (I : Ideal R₀) (f : R₀)

theorem exists_normalizedBlowupChart_localization_map : ∃ α : normalizedBlowupChart I f →+* normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f),
    (letI := α.toAlgebra
     IsLocalization.Away (algebraMap R₀ (normalizedBlowupChart I f) s)
      (normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f))) ∧
    ∀ t : R₀, α (algebraMap R₀ _ t) = algebraMap R₀' _ (algebraMap R₀ R₀' t) := by
  obtain ⟨α, hloc, hα⟩ := BlowupChartLocalizationMaps.exists_blowupChart_base_change (R₀' := R₀') s I f
  refine ⟨α, hloc, fun t => ?_⟩
  apply Subtype.ext
  exact (hα _).trans (BlowupChartLocalizationMaps.localizationMap_algebraMap f t)

include s in
theorem regular_chart_of_localization (t : R₀)
    (hreg : ∀ Q₀ : PrimeSpectrum (normalizedBlowupChart I f), algebraMap R₀ _ t ∈ Q₀.asIdeal →
      IsRegularLocalRing (Localization.AtPrime Q₀.asIdeal))
    (Q : PrimeSpectrum (normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)))
    (hQ : algebraMap R₀' _ (algebraMap R₀ R₀' t) ∈ Q.asIdeal) : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) := by
  obtain ⟨α, hloc, hα⟩ := exists_normalizedBlowupChart_localization_map (R₀' := R₀') s I f
  letI := α.toAlgebra
  haveI := hloc
  refine (isRegularLocalRing_comap_localization_iff
    (Submonoid.powers (algebraMap R₀ (normalizedBlowupChart I f) s)) Q.asIdeal).mp ?_
  refine hreg ⟨Q.asIdeal.comap (algebraMap _ _), inferInstance⟩ ?_
  show α (algebraMap R₀ _ t) ∈ Q.asIdeal
  rw [hα]
  exact hQ

theorem regular_chart_of_localized_chart (t : R₀) (Qp : PrimeSpectrum (normalizedBlowupChart I f)) (hs : algebraMap R₀ _ s ∉ Qp.asIdeal)
    (ht : algebraMap R₀ _ t ∈ Qp.asIdeal)
    (hreg : ∀ Q : PrimeSpectrum (normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)),
      algebraMap R₀' _ (algebraMap R₀ R₀' t) ∈ Q.asIdeal → IsRegularLocalRing (Localization.AtPrime Q.asIdeal)) :
    IsRegularLocalRing (Localization.AtPrime Qp.asIdeal) := by
  obtain ⟨α, hloc, hα⟩ := exists_normalizedBlowupChart_localization_map (R₀' := R₀') s I f
  letI := α.toAlgebra
  haveI := hloc
  have hdisj : Disjoint (Submonoid.powers (algebraMap R₀ (normalizedBlowupChart I f) s) :
      Set (normalizedBlowupChart I f)) Qp.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem _ Qp.isPrime.isRadical).mpr hs
  let Q : Ideal (normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)) :=
    Qp.asIdeal.map (algebraMap _ _)
  haveI hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ Qp.asIdeal Qp.isPrime hdisj
  have hrQ : IsRegularLocalRing (Localization.AtPrime Q) := by
    refine hreg ⟨Q, hQ⟩ ?_
    show algebraMap R₀' _ (algebraMap R₀ R₀' t) ∈ Q
    rw [← hα]
    exact Ideal.mem_map_of_mem _ ht
  exact isRegularLocalRing_congr
    (IsLocalization.under_map_of_isPrime_disjoint _ _ Qp.isPrime hdisj)
    ((isRegularLocalRing_comap_localization_iff
      (Submonoid.powers (algebraMap R₀ (normalizedBlowupChart I f) s)) Q).mpr hrQ)

end

theorem normalizedBlowupRegularOverIsLocal : NormalizedBlowupRegularOverIsLocal.{u} := by
  intro R _ t J h
  rw [NormalizedBlowupRegularOver.eq_1]
  intro j hj Qp hQp
  obtain ⟨A₁, _, t₁, u, u₁, Φ, J₁, hu, hΦt, hΦJ, hreg₁⟩ :=
    h (Qp.asIdeal.comap (algebraMap R (normalizedBlowupChart J j))) inferInstance hQp
  have hreg_u : NormalizedBlowupRegularOver (J.map (algebraMap R (Localization.Away u)))
      (algebraMap R (Localization.Away u) t) := by
    have h1 := BlowupChartTransport.nregOver_map_ringEquiv Φ.symm hreg₁
    rw [← hΦt, RingEquiv.symm_apply_apply, ← hΦJ, Ideal.map_symm] at h1
    convert h1 using 2
    exact (Ideal.comap_map_of_bijective (Φ : Localization.Away u →+* Localization.Away u₁) Φ.bijective).symm
  rw [NormalizedBlowupRegularOver.eq_1] at hreg_u
  exact regular_chart_of_localized_chart (R₀' := Localization.Away u) u J j t Qp hu hQp
    (fun Q hQ => hreg_u _ (Ideal.mem_map_of_mem _ hj) Q hQ)

end Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity
