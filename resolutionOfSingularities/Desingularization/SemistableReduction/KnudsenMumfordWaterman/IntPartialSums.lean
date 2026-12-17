import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

def TightSimplexPartialSumsStepOfEq : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ R, D.IsChart i ρ R →
  ∀ S, IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S → ∀ p ∈ S, ∀ p' ∈ S, D.markedCoeff i p = D.markedCoeff i p' →
    (∀ t, D.partialSum i p' t - D.partialSum i p t = 0 ∨ D.partialSum i p' t - D.partialSum i p t = 1) ∨
    (∀ t, D.partialSum i p t - D.partialSum i p' t = 0 ∨ D.partialSum i p t - D.partialSum i p' t = 1)

section
variable {α : Type*} (R : Finset α) (ν : α → ℕ)

def partialSumInt (g : α → ℤ) (t : ℕ) : ℤ := ∑ a ∈ R.filter (fun a => ν a ≤ t), g a

theorem partialSumInt_succ (g : α → ℤ) (t : ℕ) :
    partialSumInt R ν g (t + 1) = partialSumInt R ν g t + ∑ a ∈ R.filter (fun a => ν a = t + 1), g a := by
  unfold partialSumInt
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : ν a ≤ t
  · rw [if_pos (by omega : ν a ≤ t + 1), if_pos h1, if_neg (by omega : ν a ≠ t + 1)]; ring
  · by_cases h2 : ν a = t + 1
    · rw [if_pos (by omega : ν a ≤ t + 1), if_neg h1, if_pos h2]; ring
    · rw [if_neg (by omega : ¬ ν a ≤ t + 1), if_neg h1, if_neg h2]; ring

theorem sum_filter_eq_eq_apply_of_injOn {g : α → ℤ} {a : α} (hinj : Set.InjOn ν R) (ha : a ∈ R) {m : ℕ} (hm : ν a = m) :
    ∑ b ∈ R.filter (fun b => ν b = m), g b = g a := by
  rw [Finset.sum_eq_single a]
  · intro b hb hne
    rw [Finset.mem_filter] at hb
    exact absurd (hinj hb.1 ha (hb.2.trans hm.symm)) hne
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨ha, hm⟩) h

theorem sum_filter_eq_eq_zero_of_forall_ne {g : α → ℤ} {m : ℕ} (h : ∀ a ∈ R, ν a ≠ m) :
    ∑ b ∈ R.filter (fun b => ν b = m), g b = 0 :=
  Finset.sum_eq_zero fun b hb => absurd (Finset.mem_filter.1 hb).2 (h b (Finset.mem_filter.1 hb).1)

theorem partialSumInt_zero (g : α → ℤ) (h1 : ∀ a ∈ R, 1 ≤ ν a) : partialSumInt R ν g 0 = 0 :=
  Finset.sum_eq_zero fun b hb => by
    have := h1 b (Finset.mem_filter.1 hb).1
    have := (Finset.mem_filter.1 hb).2
    omega

theorem partialSumInt_eq_sum_of_le (g : α → ℤ) {N t : ℕ} (hN : ∀ a ∈ R, ν a ≤ N) (ht : N ≤ t) :
    partialSumInt R ν g t = ∑ a ∈ R, g a := by
  unfold partialSumInt
  rw [Finset.filter_true_of_mem fun a ha => (hN a ha).trans ht]

theorem partialSumInt_succ_eq_of_forall_ne (g : α → ℤ) {m : ℕ} (h : ∀ a ∈ R, ν a ≠ m + 1) :
    partialSumInt R ν g (m + 1) = partialSumInt R ν g m := by
  rw [partialSumInt_succ, sum_filter_eq_eq_zero_of_forall_ne R ν h, add_zero]

theorem partialSumInt_sub_pred_eq {g : α → ℤ} (hinj : Set.InjOn ν R) (h1 : ∀ a ∈ R, 1 ≤ ν a) {a : α} (ha : a ∈ R) :
    partialSumInt R ν g (ν a) - partialSumInt R ν g (ν a - 1) = g a := by
  have h := h1 a ha
  obtain ⟨m, hm⟩ : ∃ m, ν a = m + 1 := ⟨ν a - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, partialSumInt_succ, sum_filter_eq_eq_apply_of_injOn R ν hinj ha hm]
  ring

theorem partialSumInt_monotone {g : α → ℤ} (hg : ∀ a ∈ R, 0 ≤ g a) : Monotone (partialSumInt R ν g) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [partialSumInt_succ]
  have : 0 ≤ ∑ a ∈ R.filter (fun a => ν a = m + 1), g a :=
    Finset.sum_nonneg fun a ha => hg a (Finset.mem_filter.1 ha).1
  linarith

theorem partialSumInt_differences_eq (hinj : Set.InjOn ν R) (h1 : ∀ a ∈ R, 1 ≤ ν a) (f : ℕ → ℤ) (hf0 : f 0 = 0)
    (hfc : ∀ m, (∀ a ∈ R, ν a ≠ m + 1) → f (m + 1) = f m) (t : ℕ) :
    partialSumInt R ν (fun a => f (ν a) - f (ν a - 1)) t = f t := by
  induction t with
  | zero => rw [partialSumInt_zero R ν _ h1, hf0]
  | succ m ih =>
    rw [partialSumInt_succ, ih]
    by_cases h : ∃ a ∈ R, ν a = m + 1
    · obtain ⟨a, ha, hm⟩ := h
      rw [sum_filter_eq_eq_apply_of_injOn R ν hinj ha hm]
      rw [hm, Nat.add_sub_cancel]
      ring
    · have h' : ∀ a ∈ R, ν a ≠ m + 1 := fun a ha hm => h ⟨a, ha, hm⟩
      rw [sum_filter_eq_eq_zero_of_forall_ne R ν h', hfc m h']
      ring

end

end Desingularization.SemistableReduction.RationalConeComplexes
