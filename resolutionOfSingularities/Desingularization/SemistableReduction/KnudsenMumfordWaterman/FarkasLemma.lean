import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Finset

theorem exists_linearMap_apply_ne_zero {V : Type*} [AddCommGroup V] [Module ℚ V] {x : V} (hx : x ≠ 0) :
    ∃ u : V →ₗ[ℚ] ℚ, u x ≠ 0 := by
  by_contra h
  push Not at h
  exact hx ((Module.forall_dual_apply_eq_zero_iff ℚ x).1 h)

theorem exists_linearMap_apply_neg {V : Type*} [AddCommGroup V] [Module ℚ V] {x : V} (hx : x ≠ 0) :
    ∃ u : V →ₗ[ℚ] ℚ, u x < 0 := by
  obtain ⟨u, hu⟩ := exists_linearMap_apply_ne_zero hx
  rcases lt_or_gt_of_ne hu with h | h
  · exact ⟨u, h⟩
  · exact ⟨-u, by simpa using h⟩

theorem exists_linearMap_separating_of_not_mem_cone {V : Type*} [AddCommGroup V] [Module ℚ V] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) : ∀ (f : ι → V) (p : V),
    (¬ ∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ p = ∑ i ∈ S, c i • f i) →
    ∃ u : V →ₗ[ℚ] ℚ, (∀ i ∈ S, 0 ≤ u (f i)) ∧ u p < 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro f p hp
    have hp0 : p ≠ 0 := fun h => hp ⟨0, fun _ => le_refl _, by simp [h]⟩
    obtain ⟨u, hu⟩ := exists_linearMap_apply_neg hp0
    exact ⟨u, by simp, hu⟩
  | insert a S ha ih =>
    intro f p hp
    have hp' : ¬ ∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ p = ∑ i ∈ S, c i • f i := by
      rintro ⟨c, hc, hpc⟩
      apply hp
      refine ⟨Function.update c a 0, ?_, ?_⟩
      · intro i
        by_cases h : i = a
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hc i
      · rw [sum_insert ha, Function.update_self, zero_smul, zero_add, hpc]
        apply sum_congr rfl
        intro i hi
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    obtain ⟨u, hu, hup⟩ := ih f p hp'
    by_cases hua : 0 ≤ u (f a)
    · refine ⟨u, ?_, hup⟩
      intro i hi
      rw [mem_insert] at hi
      rcases hi with rfl | hi
      · exact hua
      · exact hu i hi
    · push Not at hua
      let π : V →ₗ[ℚ] V := LinearMap.id - (u (f a))⁻¹ • LinearMap.smulRight u (f a)
      have hπ : ∀ x, π x = x - (u x / u (f a)) • f a := by
        intro x
        simp [π, div_eq_inv_mul, mul_smul]
      have hπa : π (f a) = 0 := by
        rw [hπ, div_self (ne_of_lt hua), one_smul, sub_self]
      have hnot : ¬ ∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ π p = ∑ i ∈ S, c i • (π ∘ f) i := by
        rintro ⟨c, hc, hpc⟩
        set q := ∑ i ∈ S, c i • f i with hq
        have hpq : π p = π q := by
          rw [hpc, hq, map_sum]
          simp [map_smul]
        have huq : 0 ≤ u q := by
          rw [hq, map_sum]
          exact sum_nonneg fun i hi => by
            rw [map_smul, smul_eq_mul]; exact mul_nonneg (hc i) (hu i hi)
        set t := u p / u (f a) - u q / u (f a) with ht
        have ht0 : 0 ≤ t := by
          rw [ht, div_sub_div_same]
          exact div_nonneg_of_nonpos (by linarith) (le_of_lt hua)
        have hpe : p = q + t • f a := by
          have h1 := hpq
          rw [hπ, hπ] at h1
          calc p = (p - (u p / u (f a)) • f a) + (u p / u (f a)) • f a := by abel
            _ = (q - (u q / u (f a)) • f a) + (u p / u (f a)) • f a := by rw [h1]
            _ = q + t • f a := by rw [ht, sub_smul]; abel
        apply hp
        refine ⟨Function.update c a t, ?_, ?_⟩
        · intro i
          by_cases h : i = a
          · subst h; simpa using ht0
          · rw [Function.update_of_ne h]; exact hc i
        · rw [sum_insert ha, Function.update_self, hpe, add_comm]
          congr 1
          apply sum_congr rfl
          intro i hi
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      obtain ⟨u', hu', hu'p⟩ := ih (π ∘ f) (π p) hnot
      refine ⟨u'.comp π, ?_, hu'p⟩
      intro i hi
      rw [mem_insert] at hi
      rcases hi with rfl | hi
      · simp [hπa]
      · exact hu' i hi

theorem farkasLemma : FarkasLemma := by
  intro r S p hp
  classical
  have := exists_linearMap_separating_of_not_mem_cone (V := RatVec r) S id p (by simpa [finiteCone] using hp)
  simpa using this

end Desingularization.SemistableReduction.RationalConeComplexes
