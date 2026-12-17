import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus

theorem exists_bound_of_pow_dvd_of_ne_zero {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {E : R} (hE : E ≠ 0) :
    ∃ n : ℕ, ∀ x ∈ maximalIdeal R, ∀ a : ℕ, x ^ a ∣ E → a < n := by
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  have hex : ∃ n, E ∉ (maximalIdeal R) ^ n := by
    by_contra hc
    push Not at hc
    apply hE
    have hm : E ∈ ⨅ n, (maximalIdeal R) ^ n := Submodule.mem_iInf _ |>.2 hc
    rw [h] at hm
    exact hm
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, fun x hx a hdvd => ?_⟩
  by_contra hna
  push Not at hna
  apply hn
  obtain ⟨t, rfl⟩ := hdvd
  exact Ideal.pow_le_pow_right hna (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx a))

section
variable {T : Type u} [CommRing T] [IsLocalRing T]

theorem ne_zero_of_isPartOfRegularSystemOfParameters [IsRegularLocalRing T] {n : ℕ} (w : Fin n → T) (hw : IsPartOfRegularSystemOfParameters T w) (a : Fin n) :
    w a ≠ 0 := by
  intro h0
  obtain ⟨k, t, ht⟩ := hw
  have hI := independentInCotangent_of_isRegularParameterSystem _ ht
  have hsum : ∑ i, (Pi.single (Fin.castAdd k a) 1 : Fin (n + k) → T) i * Fin.append w t i = 0 := by
    simp only [Pi.single_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Fin.append_left, h0]
  have h1 := hI.2 _ (by rw [hsum]; exact Submodule.zero_mem _) (Fin.castAdd k a)
  simp only [Pi.single_eq_same] at h1
  exact (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem mem_maximalIdeal_of_isPartOfRegularSystemOfParameters {n : ℕ} (w : Fin n → T) (hw : IsPartOfRegularSystemOfParameters T w) (a : Fin n) :
    w a ∈ maximalIdeal T := by
  obtain ⟨k, t, ht⟩ := hw
  have : Fin.append w t (Fin.castAdd k a) ∈ maximalIdeal T := ht.1 ▸ Ideal.subset_span ⟨_, rfl⟩
  simpa only [Fin.append_left] using this

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound
