import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ImmediateExtension
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
universe u

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open Polynomial

section

theorem norm_sub_le_max {F : Type*} [NormedField F] [IsUltrametricDist F] (a b : F) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_coeff_prod_X_sub_C_le {C : Type u} [NormedField C] [IsUltrametricDist C] (s : Multiset C) (k : ℕ) :
    ‖((s.map fun r => X - Polynomial.C r).prod).coeff k‖ ≤ (s.map fun r => max 1 ‖r‖).prod := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons r s ih =>
    have hPi : 0 ≤ (s.map fun r => max 1 ‖r‖).prod :=
      Multiset.prod_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        exact le_trans zero_le_one (le_max_left _ _)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      mul_comm (X - Polynomial.C r), mul_comm (max 1 ‖r‖)]
    cases k with
    | zero =>
      rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      exact mul_le_mul (ih 0) (le_max_right _ _) (norm_nonneg _) hPi
    | succ k =>
      rw [coeff_mul_X_sub_C]
      refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
      · exact (ih k).trans (le_mul_of_one_le_right hPi (le_max_left _ _))
      · rw [norm_mul]
        exact mul_le_mul (ih (k + 1)) (le_max_right _ _) (norm_nonneg _) hPi

theorem norm_sub_eq_of_norm_lt {F : Type*} [NormedField F] [IsUltrametricDist F] {a b : F} (h : ‖b‖ < ‖a‖) :
    ‖a - b‖ = ‖a‖ := by
  refine le_antisymm ((norm_sub_le_max a b).trans (max_le le_rfl h.le)) ?_
  have key := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel] at key
  rcases le_max_iff.1 key with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 h)

theorem norm_eq_of_norm_sub_lt {F : Type*} [NormedField F] [IsUltrametricDist F] {a b : F} (h : ‖a - b‖ < ‖a‖) :
    ‖b‖ = ‖a‖ := by
  have key := norm_sub_eq_of_norm_lt h
  rwa [sub_sub_cancel] at key

theorem prod_max_one_norm_le_norm_prod {C S : Type u} [NormedField C] [NormedField S] (g : C →+* S) (u : S)
    (s : Multiset C) (h : ∀ r ∈ s, max 1 ‖r‖ ≤ ‖u - g r‖) :
    (s.map fun r => max 1 ‖r‖).prod ≤ ‖(s.map fun r => u - g r).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have hPi : 0 ≤ (s.map fun r => max 1 ‖r‖).prod :=
      Multiset.prod_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        exact le_trans zero_le_one (le_max_left _ _)
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun r hr => h r (Multiset.mem_cons_of_mem hr)) hPi (norm_nonneg _)

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
