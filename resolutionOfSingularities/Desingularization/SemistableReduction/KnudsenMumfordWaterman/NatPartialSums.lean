import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ChartCombinations

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

section
variable {α : Type*}

noncomputable def partialSumNat (R : Finset α) (ν : α → ℕ) (η : α → ℕ) (t : ℕ) : ℕ :=
  ∑ a ∈ R.filter (fun a => ν a ≤ t), η a

theorem partialSumNat_le_sum {R : Finset α} {ν : α → ℕ} (η : α → ℕ) (t : ℕ) : partialSumNat R ν η t ≤ ∑ a ∈ R, η a :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem exists_pointwise_le_sum_eq_of_le_sum (s : Finset α) (f : α → ℕ) (k : ℕ) (hk : k ≤ ∑ a ∈ s, f a) :
    ∃ g : α → ℕ, (∀ a, g a ≤ f a) ∧ ∑ a ∈ s, g a = k := by
  induction s using Finset.induction_on generalizing k with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp at hk ⊢; omega⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hk
    obtain ⟨g, hg, hgs⟩ := ih (k - min (f a) k) (by omega)
    refine ⟨fun b => if b = a then min (f a) k else g b, fun b => ?_, ?_⟩
    · by_cases hb : b = a
      · subst hb; simp
      · simp [hb, hg b]
    · rw [Finset.sum_insert ha, if_pos rfl,
        Finset.sum_congr rfl (fun b hb => if_neg (fun h : b = a => ha (h ▸ hb))), hgs]
      omega

end

theorem not_isTight_of_add_eq_add_of_lt (h20 : NotTightOfSmallerCombination) {r : ℕ} {B S : Finset (RatVec r)} {g : RatVec r → ℚ} (hS : S ⊆ B)
    {p p' q q' : RatVec r} (hp : p ∈ S) (hp' : p' ∈ S) (hq : q ∈ B) (hq' : q' ∈ B)
    (hsum : p + p' = q + q') (hg : g p + g p' < g q + g q') : ¬ IsTight B g S := by
  apply h20 r B S g (fun a => (if a = p then 1 else 0) + (if a = p' then 1 else 0))
    (fun a => (if a = q then 1 else 0) + (if a = q' then 1 else 0)) hS
  · intro a
    show (0:ℚ) ≤ (if a = p then 1 else 0) + (if a = p' then 1 else 0)
    split_ifs <;> norm_num
  · intro a
    show (0:ℚ) ≤ (if a = q then 1 else 0) + (if a = q' then 1 else 0)
    split_ifs <;> norm_num
  · simp [add_smul, Finset.sum_add_distrib, ite_smul, Finset.sum_ite_eq', hp, hp', hq, hq', hsum]
  · simp [add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq', hp, hp', hq, hq']
    linarith

end Desingularization.SemistableReduction.RationalConeComplexes
