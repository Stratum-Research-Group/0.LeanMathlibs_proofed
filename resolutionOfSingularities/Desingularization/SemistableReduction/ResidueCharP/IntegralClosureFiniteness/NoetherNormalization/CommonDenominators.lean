import Mathlib

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

open Polynomial

theorem exists_common_denominator {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (M : Submonoid R)
    (h : ∀ y : R', ∃ m ∈ M, f m * y ∈ f.range) (s : Finset R') :
    ∃ m ∈ M, ∀ y ∈ s, f m * y ∈ f.range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, M.one_mem, by simp⟩
  | insert a s _ ih =>
    obtain ⟨m, hm, hms⟩ := ih
    obtain ⟨m', hm', hma⟩ := h a
    refine ⟨m * m', M.mul_mem hm hm', fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · have e : f (m * m') * y = f m * (f m' * y) := by rw [map_mul]; ring
      rw [e]
      exact f.range.mul_mem ⟨m, rfl⟩ hma
    · have e : f (m * m') * y = f m' * (f m * y) := by rw [map_mul]; ring
      rw [e]
      exact f.range.mul_mem ⟨m', rfl⟩ (hms y hy)

theorem exists_mul_isIntegralElem_comp_of_denominators {R R' K : Type*} [CommRing R] [CommRing R'] [CommRing K] (f : R →+* R') (g : R' →+* K)
    (M : Submonoid R) (h : ∀ y : R', ∃ m ∈ M, f m * y ∈ f.range) (x : K) (hx : g.IsIntegralElem x) :
    ∃ m ∈ M, (g.comp f).IsIntegralElem (g (f m) * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨m, hm, hms⟩ := exists_common_denominator f M h (p.support.image p.coeff)
  refine ⟨m, hm, ?_⟩
  have hl : scaleRoots p (f m) ∈ lifts f := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · by_cases h0 : p.coeff i = 0
      · rw [h0, zero_mul]
        exact ⟨0, map_zero f⟩
      · have h1 : f m * p.coeff i ∈ f.range :=
          hms _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr h0))
        obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
        have e : p.coeff i * f m ^ (p.natDegree - i) = f (m ^ k) * (f m * p.coeff i) := by
          rw [hk, map_pow]; ring
        rw [e]
        exact f.range.mul_mem ⟨_, rfl⟩ h1
    · subst hi
      rw [hp.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]
      exact ⟨1, map_one f⟩
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact ⟨0, map_zero f⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl ((monic_scaleRoots_iff _).mpr hp)
  refine ⟨q, hqm, ?_⟩
  rw [← eval₂_map, hq]
  exact scaleRoots_eval₂_eq_zero g hpx

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
