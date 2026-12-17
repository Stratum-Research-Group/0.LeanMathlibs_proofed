import Mathlib

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

open Polynomial

theorem mem_span_of_isIntegral_div {C : Type u} [CommRing C] (w : C) (hw : w ∈ nonZeroDivisors C)
    (hred : IsReduced (C ⧸ Ideal.span {w})) (c : C)
    (hc : IsIntegral C (IsLocalization.mk' (Localization.Away w) c (⟨w, Submonoid.mem_powers w⟩ : Submonoid.powers w))) :
    c ∈ Ideal.span {w} := by
  obtain ⟨p, hp, hpz⟩ := hc
  have hinj : Function.Injective (algebraMap C (Localization.Away w)) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 hw)
  have h1 := scaleRoots_aeval_eq_zero (r := w) hpz
  have e : IsLocalization.mk' (Localization.Away w) (w * c) (⟨w, Submonoid.mem_powers w⟩ : Submonoid.powers w) =
      algebraMap C _ c := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, map_mul, mul_comm]
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, e, aeval_algebraMap_apply,
    ← map_zero (algebraMap C (Localization.Away w))] at h1
  have h2 : aeval c (scaleRoots p w) = 0 := hinj h1
  have h3 : (Ideal.Quotient.mk (Ideal.span {w}) c) ^ p.natDegree = 0 := by
    have h4 : (scaleRoots p w).map (Ideal.Quotient.mk (Ideal.span {w})) = X ^ p.natDegree := by
      ext i
      rw [coeff_map, coeff_scaleRoots, coeff_X_pow]
      rcases lt_trichotomy i p.natDegree with h | h | h
      · rw [if_neg h.ne, map_mul, map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self w),
          zero_pow (by omega), mul_zero]
      · subst h; rw [if_pos rfl, hp.coeff_natDegree, Nat.sub_self, pow_zero, mul_one, map_one]
      · rw [if_neg h.ne', coeff_eq_zero_of_natDegree_lt h, zero_mul, map_zero]
    have h5 : ((scaleRoots p w).map (Ideal.Quotient.mk (Ideal.span {w}))).eval
        (Ideal.Quotient.mk (Ideal.span {w}) c) = 0 := by
      rw [eval_map, eval₂_hom, ← coe_aeval_eq_eval, h2, map_zero]
    rwa [h4, eval_pow, eval_X] at h5
  exact Ideal.Quotient.eq_zero_iff_mem.1 (IsReduced.eq_zero _ ⟨_, h3⟩)

theorem exists_algebraMap_eq_of_isIntegral_divByPow {C : Type u} [CommRing C] (w : C) (hw : w ∈ nonZeroDivisors C)
    (hred : IsReduced (C ⧸ Ideal.span {w})) (k : ℕ) : ∀ c : C,
    IsIntegral C (IsLocalization.mk' (Localization.Away w) c
      (⟨w ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers w) k⟩ : Submonoid.powers w)) →
    ∃ c', algebraMap C _ c' = IsLocalization.mk' (Localization.Away w) c
      (⟨w ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers w) k⟩ : Submonoid.powers w) := by
  induction k with
  | zero =>
    intro c _
    refine ⟨c, ?_⟩
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
    simp
  | succ k ih =>
    intro c hz
    have hy : IsIntegral C
        (IsLocalization.mk' (Localization.Away w) c (⟨w, Submonoid.mem_powers w⟩ : Submonoid.powers w)) := by
      have : IsLocalization.mk' (Localization.Away w) c (⟨w, Submonoid.mem_powers w⟩ : Submonoid.powers w) =
          IsLocalization.mk' (Localization.Away w) c
            (⟨w ^ (k + 1), Submonoid.pow_mem _ (Submonoid.mem_powers w) (k + 1)⟩ : Submonoid.powers w) *
            algebraMap C _ (w ^ k) := by
        rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, ← map_mul, ← pow_succ]
        exact (IsLocalization.mk'_spec _ c _).symm
      rw [this]; exact hz.mul isIntegral_algebraMap
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_isIntegral_div w hw hred c hy)
    have e : IsLocalization.mk' (Localization.Away w) (c' * w)
        (⟨w ^ (k + 1), Submonoid.pow_mem _ (Submonoid.mem_powers w) (k + 1)⟩ : Submonoid.powers w) =
        IsLocalization.mk' (Localization.Away w) c'
          (⟨w ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers w) k⟩ : Submonoid.powers w) := by
      rw [IsLocalization.mk'_eq_iff_eq]
      congr 1
      simp only [pow_succ]; ring
    rw [e] at hz ⊢
    exact ih c' hz

theorem exists_of_isIntegral_away {C : Type u} [CommRing C] (w : C) (hw : w ∈ nonZeroDivisors C)
    (hred : IsReduced (C ⧸ Ideal.span {w})) (z : Localization.Away w) (hz : IsIntegral C z) :
    ∃ c, algebraMap C _ c = z := by
  obtain ⟨⟨c, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers w) z
  exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.exists_algebraMap_eq_of_isIntegral_divByPow w hw hred k c hz

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
