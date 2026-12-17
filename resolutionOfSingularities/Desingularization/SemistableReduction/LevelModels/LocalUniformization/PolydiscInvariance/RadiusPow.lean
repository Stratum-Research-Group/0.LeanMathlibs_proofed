import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

section
variable (w : SeminormPoint vk K)

theorem toFun_zero : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h
  have h0 := w.nonneg (-1)
  nlinarith

theorem toFun_neg {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have h := w.mul (-1) (w.R.neg_mem w.R.one_mem) x hx
  rw [neg_one_mul, toFun_neg_one, one_mul] at h
  exact h

theorem toFun_sub_le_max {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x - y) ≤ max (w.v x) (w.v y) := by
  rw [sub_eq_add_neg, ← toFun_neg w hy]
  exact w.add x hx (-y) (w.R.neg_mem hy)

theorem toFun_sum_mul_le {ι : Type*} (s : Finset ι) (f : ι → K) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) * c ≤ t) :
    (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) * c ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero, ht]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨w.R.add_mem h1.1 h2.1, ?_⟩
    calc w.v (f a + ∑ i ∈ s, f i) * c ≤ max (w.v (f a)) (w.v (∑ i ∈ s, f i)) * c :=
          mul_le_mul_of_nonneg_right (w.add _ h1.1 _ h2.1) hc
      _ = max (w.v (f a) * c) (w.v (∑ i ∈ s, f i) * c) := max_mul_of_nonneg _ _ hc
      _ ≤ t := max_le h1.2 h2.2

theorem toFun_finsum_mul_le {ι : Type*} (f : ι → K) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hf : ∀ i, f i ∈ w.R ∧ w.v (f i) * c ≤ t) : (∑ᶠ i, f i) ∈ w.R ∧ w.v (∑ᶠ i, f i) * c ≤ t := by
  classical
  by_cases h : (Function.support f).Finite
  · rw [finsum_eq_sum f h]
    exact toFun_sum_mul_le w _ f hc ht (fun i _ => hf i)
  · rw [finsum_of_infinite_support h]
    exact ⟨w.R.zero_mem, by rw [toFun_zero, zero_mul]; exact ht⟩

theorem toFun_pos_and_inv_of_isUnitIn {x : K} (hx : IsUnitIn w.R x) : 0 < w.v x ∧ w.v x⁻¹ = (w.v x)⁻¹ := by
  have hm := w.mul x hx.1 x⁻¹ hx.2.2
  rw [mul_inv_cancel₀ hx.2.1, w.one] at hm
  have hpos : 0 < w.v x := by
    rcases (w.nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hm; exact absurd hm one_ne_zero
  exact ⟨hpos, eq_inv_of_mul_eq_one_right hm.symm⟩

theorem toFun_pow {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem toFun_prod {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ w.R) :
    (∏ i ∈ s, f i) ∈ w.R ∧ w.v (∏ i ∈ s, f i) = ∏ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.mul_mem h1 h2.1, by rw [w.mul _ h1 _ h2.1, h2.2]⟩

theorem toFun_finsuppProd_pow (d : σ →₀ ℕ) (a : σ → K) (ha : ∀ i, a i ∈ w.R) :
    (d.prod fun i n => a i ^ n) ∈ w.R ∧ w.v (d.prod fun i n => a i ^ n) = d.prod fun i n => w.v (a i) ^ n := by
  unfold Finsupp.prod
  have := toFun_prod w d.support (fun i => a i ^ d i) (fun i _ => w.R.pow_mem (ha i) _)
  refine ⟨this.1, ?_⟩
  rw [this.2]
  exact Finset.prod_congr rfl (fun i _ => toFun_pow w (ha i) _)

end

section

theorem radiusPow_zero (ρ : σ → ℝ) : radiusPow ρ 0 = 1 := Finsupp.prod_zero_index

theorem radiusPow_add (ρ : σ → ℝ) (a b : σ →₀ ℕ) : radiusPow ρ (a + b) = radiusPow ρ a * radiusPow ρ b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem radiusPow_nonneg {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (d : σ →₀ ℕ) : 0 ≤ radiusPow ρ d :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _

theorem radiusPow_mono {ρ ρ' : σ → ℝ} (h : ∀ i, 0 ≤ ρ' i ∧ ρ' i ≤ ρ i) (d : σ →₀ ℕ) : radiusPow ρ' d ≤ radiusPow ρ d :=
  Finset.prod_le_prod₀ (fun i _ => pow_nonneg (h i).1 _) (fun i _ => pow_le_pow_left₀ (h i).1 (h i).2 _)

theorem radiusPow_single (ρ : σ → ℝ) (i : σ) : radiusPow ρ (Finsupp.single i 1) = ρ i := by
  unfold radiusPow; rw [Finsupp.prod_single_index] <;> simp

theorem radiusPow_mul (a b : σ → ℝ) (d : σ →₀ ℕ) : radiusPow (fun i => a i * b i) d = radiusPow a d * radiusPow b d := by
  unfold radiusPow; simp_rw [mul_pow]; exact Finsupp.prod_mul

theorem radiusPow_const (r : ℝ) (d : σ →₀ ℕ) : radiusPow (fun _ => r) d = r ^ Finsupp.degree d := by
  unfold radiusPow Finsupp.prod; rw [Finset.prod_pow_eq_pow_sum]; rfl

theorem radiusPow_one (d : σ →₀ ℕ) : radiusPow (fun _ : σ => (1 : ℝ)) d = 1 := by rw [radiusPow_const, one_pow]

theorem radiusPow_sumElim (ρ : σ → ℝ) (ρ' : σ' → ℝ) (D : σ ⊕ σ' →₀ ℕ) :
    radiusPow (Sum.elim ρ ρ') D = radiusPow ρ (Finsupp.sumFinsuppEquivProdFinsupp D).1 *
      radiusPow ρ' (Finsupp.sumFinsuppEquivProdFinsupp D).2 := by
  conv_lhs => rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply D]
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]
  unfold radiusPow
  rw [Finsupp.prod_sumElim]
  rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties
