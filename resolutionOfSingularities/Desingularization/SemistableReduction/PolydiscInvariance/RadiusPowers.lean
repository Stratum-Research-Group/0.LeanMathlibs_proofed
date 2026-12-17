import Desingularization.SemistableReduction.PolydiscInvariance.ImageDirectionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_ring_of_ring_eq_top {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by
  rw [hw]
  exact Algebra.mem_top

theorem toFun_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_mul {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (mem_ring_of_ring_eq_top hw x) y (mem_ring_of_ring_eq_top hw y)

theorem toFun_add_le_max {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) (x y : K) : w.v (x + y) ≤ max (w.v x) (w.v y) :=
  w.add x (mem_ring_of_ring_eq_top hw x) y (mem_ring_of_ring_eq_top hw y)

theorem ne_zero_of_toFun_eq_one {w : Desingularization.LogRegularModels.SeminormPoint k K} {h : K} (h1 : w.v h = 1) : h ≠ 0 := by
  rintro rfl
  rw [toFun_zero] at h1
  exact zero_ne_one h1

theorem toFun_inv_of_toFun_eq_one {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) {h : K} (h1 : w.v h = 1) : w.v h⁻¹ = 1 := by
  have e := toFun_mul hw h h⁻¹
  rw [mul_inv_cancel₀ (ne_zero_of_toFun_eq_one h1), w.one, h1, one_mul] at e
  exact e.symm

theorem toFun_div_of_toFun_eq_one {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) (g : K) {h : K} (h1 : w.v h = 1) :
    w.v (g / h) = w.v g := by
  rw [div_eq_mul_inv, toFun_mul hw, toFun_inv_of_toFun_eq_one hw h1, mul_one]

theorem toFun_pow {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w.one]
  | succ n ih => rw [pow_succ, pow_succ, toFun_mul hw, ih]

theorem toFun_prod {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) {ι : Type*} (s : Finset ι) (f : ι → K) :
    w.v (∏ a ∈ s, f a) = ∏ a ∈ s, w.v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w.one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFun_mul hw, ih]

theorem toFun_sum_le {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) {ι : Type*} (s : Finset ι) (f : ι → K) (t : ℝ)
    (ht : 0 ≤ t) (h : ∀ a ∈ s, w.v (f a) ≤ t) : w.v (∑ a ∈ s, f a) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, toFun_zero]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (toFun_add_le_max hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem radiusPow_eq_prod_support {σ : Type} (ρ : σ → ℝ) (d : σ →₀ ℕ) : radiusPow ρ d = ∏ a ∈ d.support, ρ a ^ d a := rfl

theorem radiusPow_nonneg {σ : Type} {ρ : σ → ℝ} (h0 : ∀ a, 0 ≤ ρ a) (d : σ →₀ ℕ) : 0 ≤ radiusPow ρ d :=
  Finset.prod_nonneg fun a _ => pow_nonneg (h0 a) _

theorem radiusPow_le_one {σ : Type} {ρ : σ → ℝ} (h0 : ∀ a, 0 ≤ ρ a) (h1 : ∀ a, ρ a ≤ 1)
    (d : σ →₀ ℕ) : radiusPow ρ d ≤ 1 :=
  Finset.prod_le_one₀ (fun a _ => pow_nonneg (h0 a) _) (fun a _ => pow_le_one₀ (h0 a) (h1 a))

theorem radiusPow_le_of_ne_zero {σ : Type} {ρ : σ → ℝ} (h0 : ∀ a, 0 ≤ ρ a) (h1 : ∀ a, ρ a ≤ 1) (d : σ →₀ ℕ)
    {a : σ} (ha : d a ≠ 0) : radiusPow ρ d ≤ ρ a := by
  classical
  rw [radiusPow_eq_prod_support, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.2 ha)]
  have hp : ∏ b ∈ d.support.erase a, ρ b ^ d b ≤ 1 :=
    Finset.prod_le_one₀ (fun b _ => pow_nonneg (h0 b) _) (fun b _ => pow_le_one₀ (h0 b) (h1 b))
  calc ρ a ^ d a * ∏ b ∈ d.support.erase a, ρ b ^ d b ≤ ρ a ^ d a * 1 :=
        mul_le_mul_of_nonneg_left hp (pow_nonneg (h0 a) _)
    _ ≤ ρ a := by
        rw [mul_one]
        exact pow_le_of_le_one (h0 a) (h1 a) ha

theorem radiusPow_eq_one {σ : Type} {ρ : σ → ℝ} (d : σ →₀ ℕ) (h : ∀ a, d a ≠ 0 → ρ a = 1) :
    radiusPow ρ d = 1 :=
  Finset.prod_eq_one fun a ha => by
    show ρ a ^ d a = 1
    rw [h a (Finsupp.mem_support_iff.1 ha), one_pow]

end Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
