import Desingularization.FunctorialResolution.NormalizedBlowupCharts.Definitions
import Desingularization.FunctorialResolution.RegularityAlongSmooth.BaseAndFiberCriterion
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

lemma isRegularLocalRing_of_ringEquiv {C R : Type*} [CommRing C] [CommRing R] (ψ : C ≃+* R) (q : Ideal R) [q.IsPrime]
    (p : Ideal C) [p.IsPrime] (hp : p = q.comap ψ) (h : IsRegularLocalRing (Localization.AtPrime p)) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  subst hp
  have := h
  refine IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime (q.comap ψ))
    (IsLocalization.ringEquivOfRingEquiv (M := (q.comap ψ).primeCompl) (Localization.AtPrime (q.comap ψ))
      (T := q.primeCompl) (Localization.AtPrime q) ψ ?_)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨ψ.symm x, by simpa [Ideal.primeCompl] using hx, by simp⟩

lemma isRegularLocalRing_of_away {C : Type*} [CommRing C] (g : C) (p : Ideal C) [hp : p.IsPrime] (hg : g ∉ p)
    (h : ∀ (Q : Ideal (Localization.Away g)) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have hdisj : Disjoint (Submonoid.powers g : Set C) (p : Set C) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hg (hp.mem_of_pow_mem n hn)
  have hQ : (p.map (algebraMap C (Localization.Away g))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ p hp hdisj
  have hc : (p.map (algebraMap C (Localization.Away g))).comap (algebraMap C (Localization.Away g)) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) _ hp hdisj
  have := h (p.map (algebraMap C (Localization.Away g)))
  have hreg : IsRegularLocalRing (Localization.AtPrime
      ((p.map (algebraMap C (Localization.Away g))).comap (algebraMap C (Localization.Away g)))) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
      (Submonoid.powers g) (p.map (algebraMap C (Localization.Away g)))).symm.toRingEquiv
  exact isRegularLocalRing_of_ringEquiv (RingEquiv.refl C) p _ (hc.trans (by ext; rfl)) hreg

lemma isIntegral_map_subalgebra {A L K : Type*} [CommRing A] [CommRing L] [CommRing K] [Algebra A L] [Algebra A K]
    (θ : L →ₐ[A] K) (E : Subalgebra A L) {c : L} (hc : IsIntegral E c) : IsIntegral (E.map θ) (θ c) := by
  refine IsIntegral.map_of_comp_eq (AlgHom.subalgebraMap E θ).toRingHom θ.toRingHom ?_ hc
  ext x
  rfl

end Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer
