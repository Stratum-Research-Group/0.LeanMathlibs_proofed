import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceIdealPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryLogStratification
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

def faceIdeal (R : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)
    (G : AddSubmonoid (Fin r → ℤ)) : Ideal R :=
  Ideal.span {x : R | ∃ a ∈ Q, a ∉ G ∧ (x : K) = unitMonomial e a}

theorem exists_spec_of_faceIdeal_isPrime {R : Subalgebra k K} {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)
    (G : AddSubmonoid (Fin r → ℤ)) (hGQ : G ≤ Q) (hmemR : ∀ a ∈ Q, unitMonomial e a ∈ R)
    (hP : (faceIdeal R Q e G).IsPrime)
    (hG : ∀ a (ha : a ∈ G), (⟨unitMonomial e a, hmemR a (hGQ ha)⟩ : R) ∉ faceIdeal R Q e G) :
    ∃ η ∈ spec R, (∀ a ∈ G, IsUnitIn η (unitMonomial e a)) ∧
      ∀ R' ∈ spec R, ((∀ a ∈ Q, a ∉ G → ¬ IsUnitIn R' (unitMonomial e a)) ↔ R' ≤ η) := by
  set P := faceIdeal R Q e G with hPdef
  refine ⟨localizationAt R P, ⟨P, hP, rfl⟩, fun a haG => ?_, fun R' hR' => ?_⟩
  · change IsUnitIn (localizationAt R P) ((⟨unitMonomial e a, hmemR a (hGQ haG)⟩ : R) : K)
    rw [AwayLocalization.isUnitIn_localizationAt_iff hP]
    exact hG a haG
  · obtain ⟨P', hP', rfl⟩ := hR'
    constructor
    · intro hnon
      apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.localizationAt_le_localizationAt
      rw [hPdef, faceIdeal, Ideal.span_le]
      rintro x ⟨a, ha, haF, hx⟩
      have hx' : x = ⟨unitMonomial e a, hmemR a ha⟩ := Subtype.ext hx
      have h := hnon a ha haF
      rw [hx']
      by_contra hn
      exact h ((AwayLocalization.isUnitIn_localizationAt_iff hP' _).2 hn)
    · intro hle a ha haF hU
      have hUη : IsUnitIn (localizationAt R P) (unitMonomial e a) := ⟨hle hU.1, hU.2.1, hle hU.2.2⟩
      change IsUnitIn (localizationAt R P) ((⟨unitMonomial e a, hmemR a ha⟩ : R) : K) at hUη
      rw [AwayLocalization.isUnitIn_localizationAt_iff hP] at hUη
      exact hUη (Ideal.subset_span ⟨a, ha, haF, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal
