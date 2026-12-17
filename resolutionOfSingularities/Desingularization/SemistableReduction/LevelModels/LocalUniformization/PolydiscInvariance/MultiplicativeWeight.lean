import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).mpr (fun h => h.2.1 rfl)

lemma toFun_neg_one (w : SeminormPoint vk K) : w.v (-1) = 1 := by
  have h := w.mul (-1) (neg_mem (one_mem _)) (-1) (neg_mem (one_mem _))
  rw [neg_one_mul, neg_neg, w.one] at h
  have h0 := w.nonneg (-1)
  nlinarith

lemma toFun_neg (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have h := w.mul (-1) (neg_mem (one_mem _)) x hx
  rw [neg_one_mul, toFun_neg_one, one_mul] at h
  exact h

lemma toFun_add_eq_of_lt (w : SeminormPoint vk K) {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) (h : w.v y < w.v x) :
    w.v (x + y) = w.v x := by
  have h1 := w.add x hx y hy
  have h2 := w.add (x + y) (add_mem hx hy) (-y) (neg_mem hy)
  rw [add_neg_cancel_right, toFun_neg w hy] at h2
  rw [max_eq_left h.le] at h1
  apply le_antisymm h1
  rcases le_max_iff.mp h2 with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.mpr h)

lemma toFun_pow (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

lemma toFun_sum_mul_le (w : SeminormPoint vk K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ w.R)
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (h : ∀ i ∈ s, w.v (f i) * W ≤ C) :
    w.v (∑ i ∈ s, f i) * W ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero, hC]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ∈ w.R := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 := w.add (f a) hfa _ (sum_mem hfs)
    calc w.v (f a + ∑ i ∈ s, f i) * W ≤ max (w.v (f a)) (w.v (∑ i ∈ s, f i)) * W :=
          mul_le_mul_of_nonneg_right h1 hW
      _ = max (w.v (f a) * W) (w.v (∑ i ∈ s, f i) * W) := max_mul_of_nonneg _ _ hW
      _ ≤ C := max_le (h a (Finset.mem_insert_self a s))
          (ih hfs (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma toFun_sum_mul_lt (w : SeminormPoint vk K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ w.R)
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 < C) (h : ∀ i ∈ s, w.v (f i) * W < C) :
    w.v (∑ i ∈ s, f i) * W < C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero, hC]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ∈ w.R := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 := w.add (f a) hfa _ (sum_mem hfs)
    calc w.v (f a + ∑ i ∈ s, f i) * W ≤ max (w.v (f a)) (w.v (∑ i ∈ s, f i)) * W :=
          mul_le_mul_of_nonneg_right h1 hW
      _ = max (w.v (f a) * W) (w.v (∑ i ∈ s, f i) * W) := max_mul_of_nonneg _ _ hW
      _ < C := max_lt (h a (Finset.mem_insert_self a s))
          (ih hfs (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def IsMultiplicativeWeight (W : (σ →₀ ℕ) → ℝ) : Prop := W 0 = 1 ∧ (∀ d, 0 ≤ W d) ∧ ∀ d e, W (d + e) = W d * W e

lemma isMultiplicativeWeight_radiusPow {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) : IsMultiplicativeWeight (radiusPow ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [radiusPow]
  · intro d; unfold radiusPow Finsupp.prod; exact Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _
  · intro d e; unfold radiusPow
    exact Finsupp.prod_add_index' (fun i => pow_zero _) (fun i a b => pow_add _ _ _)

lemma isMultiplicativeWeight_mul_pow_degree {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) {s : ℝ} (hs : 0 ≤ s) :
    IsMultiplicativeWeight (fun d => W d * s ^ Finsupp.degree d) := by
  refine ⟨by simp [hW.1], fun d => mul_nonneg (hW.2.1 d) (pow_nonneg hs _), fun d e => ?_⟩
  simp only [map_add, pow_add, hW.2.2]
  ring

lemma hasCoeffsIn_mul (w : SeminormPoint vk K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn w.R F) (hG : HasCoeffsIn w.R G) :
    HasCoeffsIn w.R (F * G) := by
  classical
  intro d; rw [coeff_mul]
  exact sum_mem fun p _ => mul_mem (hF _) (hG _)

lemma hasCoeffsIn_pow (w : SeminormPoint vk K) {F : MvPowerSeries σ K} (hF : HasCoeffsIn w.R F) (n : ℕ) :
    HasCoeffsIn w.R (F ^ n) := by
  classical
  induction n with
  | zero => intro d; rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul w ih hF

lemma toFun_coeff_mul_weight_le (w : SeminormPoint vk K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn w.R F) (hG : HasCoeffsIn w.R G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hFa : ∀ d, w.v (coeff d F) * W d ≤ a) (hGb : ∀ d, w.v (coeff d G) * W d ≤ b) (c : σ →₀ ℕ) :
    w.v (coeff c (F * G)) * W c ≤ a * b := by
  classical
  rw [coeff_mul]
  refine toFun_sum_mul_le w _ _ (fun p _ => mul_mem (hF _) (hG _)) (hW.2.1 c) (mul_nonneg ha hb) ?_
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [w.mul _ (hF _) _ (hG _), ← hp, hW.2.2]
  calc w.v (coeff p.1 F) * w.v (coeff p.2 G) * (W p.1 * W p.2)
        = (w.v (coeff p.1 F) * W p.1) * (w.v (coeff p.2 G) * W p.2) := by ring
    _ ≤ a * b := mul_le_mul (hFa _) (hGb _) (mul_nonneg (w.nonneg _) (hW.2.1 _)) ha

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
