import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RadiusRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (w : SeminormPoint vk K')

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h1 := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h1
  rcases mul_self_eq_one_iff.mp h1.symm with h | h
  · exact h
  · linarith [w.nonneg (-1)]

theorem toFun_neg {x : K'} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  rw [← neg_one_mul, w.mul _ (w.R.neg_mem w.R.one_mem) _ hx, toFun_neg_one, one_mul]

theorem toFun_sub_le_max {x y : K'} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x - y) ≤ max (w.v x) (w.v y) := by
  rw [sub_eq_add_neg]
  have := w.add x hx (-y) (w.R.neg_mem hy)
  rwa [toFun_neg w hy] at this

theorem toFun_lt_one_iff_of_toFun_sub_lt_one {x x₁ : K'} (hx : x ∈ w.R) (hx₁ : x₁ ∈ w.R) (h : w.v (x - x₁) < 1) :
    w.v x < 1 ↔ w.v x₁ < 1 := by
  have hd : x - x₁ ∈ w.R := w.R.sub_mem hx hx₁
  constructor
  · intro hlt
    have e : x₁ = x - (x - x₁) := by ring
    rw [e]
    exact lt_of_le_of_lt (toFun_sub_le_max w hx hd) (max_lt hlt h)
  · intro hlt
    have e : x = x₁ + (x - x₁) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.add _ hx₁ _ hd) (max_lt hlt h)

end

theorem exists_mem_adjoin_toFun_sub_lt_one (w w' : SeminormPoint vk K') {T T₁ : Set K'} (hT₁ : T₁ ⊆ T)
    (hT : ∀ t ∈ T, (t ∈ w.R ∧ w.v t ≤ 1) ∧ (t ∈ w'.R ∧ w'.v t ≤ 1))
    (hlt : ∀ t ∈ T, t ∉ T₁ → w.v t < 1 ∧ w'.v t < 1) {x : K'} (hx : x ∈ Algebra.adjoin vk.integer T) :
    ∃ x₁ ∈ Algebra.adjoin vk.integer T₁, w.v (x - x₁) < 1 ∧ w'.v (x - x₁) < 1 := by
  have hA : ∀ y ∈ Algebra.adjoin vk.integer T, (y ∈ w.R ∧ w.v y ≤ 1) ∧ (y ∈ w'.R ∧ w'.v y ≤ 1) := fun y hy =>
    ⟨mem_support_and_le_one_of_mem_adjoin w (fun t ht => (hT t ht).1) hy, mem_support_and_le_one_of_mem_adjoin w' (fun t ht => (hT t ht).2) hy⟩
  have hA₁ : ∀ y ∈ Algebra.adjoin vk.integer T₁, (y ∈ w.R ∧ w.v y ≤ 1) ∧ (y ∈ w'.R ∧ w'.v y ≤ 1) := fun y hy =>
    hA y (Algebra.adjoin_mono hT₁ hy)
  have hv0 : ∀ u : SeminormPoint vk K', u.v 0 < 1 := fun u => by rw [toFun_zero]; exact one_pos
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    by_cases h : x ∈ T₁
    · exact ⟨x, Algebra.subset_adjoin h, by rw [sub_self]; exact hv0 w, by rw [sub_self]; exact hv0 w'⟩
    · exact ⟨0, Subalgebra.zero_mem _, by rw [sub_zero]; exact (hlt x hx h).1, by rw [sub_zero]; exact (hlt x hx h).2⟩
  | algebraMap r =>
    exact ⟨algebraMap vk.integer K' r, Subalgebra.algebraMap_mem _ r, by rw [sub_self]; exact hv0 w,
      by rw [sub_self]; exact hv0 w'⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨x₁, hx₁, a1, a2⟩ := ihx
    obtain ⟨y₁, hy₁, b1, b2⟩ := ihy
    refine ⟨x₁ + y₁, Subalgebra.add_mem _ hx₁ hy₁, ?_, ?_⟩
    · have e : x + y - (x₁ + y₁) = (x - x₁) + (y - y₁) := by ring
      rw [e]
      exact lt_of_le_of_lt (w.add _ (w.R.sub_mem (hA x hx).1.1 (hA₁ x₁ hx₁).1.1) _
        (w.R.sub_mem (hA y hy).1.1 (hA₁ y₁ hy₁).1.1)) (max_lt a1 b1)
    · have e : x + y - (x₁ + y₁) = (x - x₁) + (y - y₁) := by ring
      rw [e]
      exact lt_of_le_of_lt (w'.add _ (w'.R.sub_mem (hA x hx).2.1 (hA₁ x₁ hx₁).2.1) _
        (w'.R.sub_mem (hA y hy).2.1 (hA₁ y₁ hy₁).2.1)) (max_lt a2 b2)
  | mul x y hx hy ihx ihy =>
    obtain ⟨x₁, hx₁, a1, a2⟩ := ihx
    obtain ⟨y₁, hy₁, b1, b2⟩ := ihy
    refine ⟨x₁ * y₁, Subalgebra.mul_mem _ hx₁ hy₁, ?_, ?_⟩
    all_goals
      have e : x * y - x₁ * y₁ = x * (y - y₁) + (x - x₁) * y₁ := by ring
      rw [e]
    · have hx' := (hA x hx).1
      have hy' := (hA y hy).1
      have hx₁' := (hA₁ x₁ hx₁).1
      have hy₁' := (hA₁ y₁ hy₁).1
      have m1 : x * (y - y₁) ∈ w.R := w.R.mul_mem hx'.1 (w.R.sub_mem hy'.1 hy₁'.1)
      have m2 : (x - x₁) * y₁ ∈ w.R := w.R.mul_mem (w.R.sub_mem hx'.1 hx₁'.1) hy₁'.1
      refine lt_of_le_of_lt (w.add _ m1 _ m2) (max_lt ?_ ?_)
      · rw [w.mul _ hx'.1 _ (w.R.sub_mem hy'.1 hy₁'.1)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (w.nonneg _) hx'.2) b1
      · rw [w.mul _ (w.R.sub_mem hx'.1 hx₁'.1) _ hy₁'.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) hy₁'.2) a1
    · have hx' := (hA x hx).2
      have hy' := (hA y hy).2
      have hx₁' := (hA₁ x₁ hx₁).2
      have hy₁' := (hA₁ y₁ hy₁).2
      have m1 : x * (y - y₁) ∈ w'.R := w'.R.mul_mem hx'.1 (w'.R.sub_mem hy'.1 hy₁'.1)
      have m2 : (x - x₁) * y₁ ∈ w'.R := w'.R.mul_mem (w'.R.sub_mem hx'.1 hx₁'.1) hy₁'.1
      refine lt_of_le_of_lt (w'.add _ m1 _ m2) (max_lt ?_ ?_)
      · rw [w'.mul _ hx'.1 _ (w'.R.sub_mem hy'.1 hy₁'.1)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (w'.nonneg _) hx'.2) b2
      · rw [w'.mul _ (w'.R.sub_mem hx'.1 hx₁'.1) _ hy₁'.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (w'.nonneg _) hy₁'.2) a2

theorem toFun_lt_one_iff_of_eq_on_adjoin (w w' : SeminormPoint vk K') {T T₁ : Set K'} (hT₁ : T₁ ⊆ T)
    (hT : ∀ t ∈ T, (t ∈ w.R ∧ w.v t ≤ 1) ∧ (t ∈ w'.R ∧ w'.v t ≤ 1))
    (hlt : ∀ t ∈ T, t ∉ T₁ → w.v t < 1 ∧ w'.v t < 1)
    (heq : ∀ y ∈ Algebra.adjoin vk.integer T₁, w.v y = w'.v y) {x : K'} (hx : x ∈ Algebra.adjoin vk.integer T) :
    w.v x < 1 ↔ w'.v x < 1 := by
  obtain ⟨x₁, hx₁, h1, h2⟩ := exists_mem_adjoin_toFun_sub_lt_one w w' hT₁ hT hlt hx
  have hA := mem_support_and_le_one_of_mem_adjoin w (fun t ht => (hT t ht).1) hx
  have hA' := mem_support_and_le_one_of_mem_adjoin w' (fun t ht => (hT t ht).2) hx
  have hB := mem_support_and_le_one_of_mem_adjoin w (fun t ht => (hT t (hT₁ ht)).1) hx₁
  have hB' := mem_support_and_le_one_of_mem_adjoin w' (fun t ht => (hT t (hT₁ ht)).2) hx₁
  rw [toFun_lt_one_iff_of_toFun_sub_lt_one w hA.1 hB.1 h1, toFun_lt_one_iff_of_toFun_sub_lt_one w' hA'.1 hB'.1 h2, heq x₁ hx₁]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
