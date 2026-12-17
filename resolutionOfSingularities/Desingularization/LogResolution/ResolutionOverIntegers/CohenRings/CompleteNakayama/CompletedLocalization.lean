import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompletedLocalizationPBasis
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

namespace CompletedChartLocalization

section
variable {p n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (h : S)

noncomputable abbrev localizationAdicIdeal : Ideal (Localization.Away h) := C.completionIdeal.map (algebraMap S (Localization.Away h))

abbrev CompletedLocalization : Type u := AdicCompletion (localizationAdicIdeal C h) (Localization.Away h)

noncomputable def toCompletedLocalization : S →+* CompletedLocalization C h :=
  (algebraMap (Localization.Away h) (CompletedLocalization C h)).comp (algebraMap S (Localization.Away h))

theorem adicIdeal_toCompletedLocalization_eq_map : adicIdeal C (toCompletedLocalization C h) = (localizationAdicIdeal C h).map (algebraMap (Localization.Away h) (CompletedLocalization C h)) := by
  show adicIdeal C (toCompletedLocalization C h) = (C.completionIdeal.map (algebraMap S (Localization.Away h))).map _
  rw [Ideal.map_map]
  change adicIdeal C (toCompletedLocalization C h) = C.completionIdeal.map (toCompletedLocalization C h)
  rw [StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]
  rfl

theorem evalAlgHom_algebraMap (m : ℕ) (r : Localization.Away h) :
    AdicCompletion.evalₐ (localizationAdicIdeal C h) m (algebraMap (Localization.Away h) (CompletedLocalization C h) r) =
      Ideal.Quotient.mk _ r := by
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq]

theorem mem_adicIdeal_pow_of_evalAlgHom_eq_zero (hS : IsNoetherianRing S) (m : ℕ) (x : CompletedLocalization C h)
    (hx : AdicCompletion.evalₐ (localizationAdicIdeal C h) m x = 0) : x ∈ adicIdeal C (toCompletedLocalization C h) ^ m := by
  have fg : (localizationAdicIdeal C h).FG := IsNoetherian.noetherian _
  have hle : (localizationAdicIdeal C h) ^ m ≤ (localizationAdicIdeal C h) ^ m • (⊤ : Ideal (Localization.Away h)) := by
    rw [smul_eq_mul, Ideal.mul_top]
  have h1 : AdicCompletion.eval (localizationAdicIdeal C h) (Localization.Away h) m x = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval (localizationAdicIdeal C h) x hle, hx, map_zero]
  have h2 : x ∈ ((localizationAdicIdeal C h) ^ m • ⊤ : Submodule (Localization.Away h) (CompletedLocalization C h)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (M := Localization.Away h) (n := m) fg]
    exact LinearMap.mem_ker.mpr h1
  rw [Ideal.smul_top_eq_map] at h2
  rw [adicIdeal_toCompletedLocalization_eq_map, ← Ideal.map_pow]
  exact h2

theorem evalAlgHom_eq_zero_of_mem_adicIdeal_pow (m : ℕ) (x : CompletedLocalization C h) (hx : x ∈ adicIdeal C (toCompletedLocalization C h) ^ m) :
    AdicCompletion.evalₐ (localizationAdicIdeal C h) m x = 0 := by
  rw [adicIdeal_toCompletedLocalization_eq_map, ← Ideal.map_pow] at hx
  let e : CompletedLocalization C h →+* Localization.Away h ⧸ localizationAdicIdeal C h ^ m := (AdicCompletion.evalₐ (localizationAdicIdeal C h) m).toRingHom
  have h1 := Ideal.mem_map_of_mem e hx
  rw [Ideal.map_map] at h1
  have hc : e.comp (algebraMap (Localization.Away h) (CompletedLocalization C h)) = Ideal.Quotient.mk _ := by
    ext r; exact evalAlgHom_algebraMap C h m r
  rw [hc, Ideal.map_quotient_self, Ideal.mem_bot] at h1
  exact h1

theorem isCompletedLocalization_completedLocalization : IsCompletedLocalization C h (CompletedLocalization C h) (toCompletedLocalization C h) := by
  haveI := C.noeth
  have fg : (localizationAdicIdeal C h).FG := IsNoetherian.noetherian _
  refine ⟨?_, ?_, fun m a => ?_, fun m s hs => ?_⟩
  · exact (IsLocalization.Away.algebraMap_isUnit h).map (algebraMap (Localization.Away h) (CompletedLocalization C h))
  · rw [adicIdeal_toCompletedLocalization_eq_map]; exact AdicCompletion.isAdicComplete_self (localizationAdicIdeal C h) fg
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (localizationAdicIdeal C h) m a)
    obtain ⟨⟨s, ⟨_, k, rfl⟩⟩, hsk⟩ := IsLocalization.surj (Submonoid.powers h) r
    refine ⟨s, k, mem_adicIdeal_pow_of_evalAlgHom_eq_zero C h C.noeth m _ ?_⟩
    simp only at hsk
    rw [map_sub, map_mul, map_pow, ← hr]
    simp only [toCompletedLocalization, RingHom.comp_apply, evalAlgHom_algebraMap]
    rw [← map_pow, ← map_mul, ← map_sub, ← map_pow, hsk, sub_self, map_zero]
  · have h1 := evalAlgHom_eq_zero_of_mem_adicIdeal_pow C h m _ hs
    simp only [toCompletedLocalization, RingHom.comp_apply, evalAlgHom_algebraMap] at h1
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    have h1' : algebraMap S (Localization.Away h) s ∈ (C.completionIdeal ^ m).map (algebraMap S (Localization.Away h)) := by
      rw [Ideal.map_pow]; exact h1
    obtain ⟨⟨i, ⟨_, a, rfl⟩⟩, hi⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h) _).mp h1'
    simp only at hi
    rw [← map_mul] at hi
    obtain ⟨⟨_, b, rfl⟩, hb⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers h) _).mp hi
    simp only at hb
    refine ⟨b + a, ?_⟩
    have e : h ^ (b + a) * s = h ^ b * (s * h ^ a) := by ring
    rw [e, hb]
    exact Ideal.mul_mem_left _ _ i.2

end

end CompletedChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.CompletedChartLocalization

theorem exists_strictLogChart_completedLocalization (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]
    (C : StrictLogChart p n S) (h : S) :
    ∃ C' : StrictLogChart p n (CompletedLocalization C h), C'.τ = (toCompletedLocalization C h).comp C.τ ∧ C'.xs = C.xs ∧ C'.α = C.α ∧
      C'.g = toCompletedLocalization C h C.g := by
  haveI := C.noeth
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian.{u} (Localization.Away h) (localizationAdicIdeal C h)
  exact completedLocalizationIsChart p n S (CompletedLocalization C h) C h (toCompletedLocalization C h) (isCompletedLocalization_completedLocalization C h) inferInstance

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
