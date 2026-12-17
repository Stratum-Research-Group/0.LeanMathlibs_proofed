import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartSubringScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnGroundTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonPolynomialEstimates
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem summable_norm_mul_pow {a : ℕ → Ω} {ζ : Ω} (ha : ∀ e, ‖a e‖ ≤ 1) (hζ : ‖ζ‖ < 1) :
    Summable fun e => ‖a e * ζ ^ e‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hζ)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (ha e)

theorem summable_mul_pow [CompleteSpace Ω] {a : ℕ → Ω} {ζ : Ω} (ha : ∀ e, ‖a e‖ ≤ 1) (hζ : ‖ζ‖ < 1) :
    Summable fun e => a e * ζ ^ e := (summable_norm_mul_pow ha hζ).of_norm

theorem tsum_add_mul_pow [CompleteSpace Ω] {a b : ℕ → Ω} {ζ : Ω} (ha : ∀ e, ‖a e‖ ≤ 1) (hb : ∀ e, ‖b e‖ ≤ 1)
    (hζ : ‖ζ‖ < 1) :
    ∑' e, (a e + b e) * ζ ^ e = (∑' e, a e * ζ ^ e) + ∑' e, b e * ζ ^ e := by
  rw [← (summable_mul_pow ha hζ).tsum_add (summable_mul_pow hb hζ)]
  exact tsum_congr fun e => by ring

theorem norm_tsum_mul_pow_le_one [CompleteSpace Ω] {a : ℕ → Ω} {ζ : Ω} (ha : ∀ e, ‖a e‖ ≤ 1) (hζ : ‖ζ‖ < 1) :
    ‖∑' e, a e * ζ ^ e‖ ≤ 1 := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun e => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (ha e) (by positivity) (pow_le_one₀ (norm_nonneg _) hζ.le)

theorem norm_tsum_mul_pow_sub_coeff_zero_lt_one [CompleteSpace Ω] {a : ℕ → Ω} {ζ : Ω} (ha : ∀ e, ‖a e‖ ≤ 1) (hζ : ‖ζ‖ < 1) :
    ‖∑' e, a e * ζ ^ e - a 0‖ < 1 := by
  rw [(summable_mul_pow ha hζ).tsum_eq_zero_add, pow_zero, mul_one, add_sub_cancel_left]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg ζ) fun e => ?_) hζ
  rw [norm_mul, norm_pow]
  calc ‖a (e + 1)‖ * ‖ζ‖ ^ (e + 1) ≤ 1 * ‖ζ‖ ^ (e + 1) := by gcongr; exact ha _
    _ = ‖ζ‖ ^ e * ‖ζ‖ := by rw [one_mul, pow_succ]
    _ ≤ 1 * ‖ζ‖ := by gcongr; exact pow_le_one₀ (norm_nonneg _) hζ.le
    _ = ‖ζ‖ := one_mul _

open Finset in
theorem tsum_sum_antidiagonal_mul_pow_eq_mul [CompleteSpace Ω] {a b : ℕ → Ω} {ζ : Ω} (ha : ∀ e, ‖a e‖ ≤ 1) (hb : ∀ e, ‖b e‖ ≤ 1)
    (hζ : ‖ζ‖ < 1) :
    ∑' e, (∑ p ∈ antidiagonal e, a p.1 * b p.2) * ζ ^ e = (∑' e, a e * ζ ^ e) * ∑' e, b e * ζ ^ e := by
  have h1 : Summable fun e => ‖a e * ζ ^ e‖ := summable_norm_mul_pow ha hζ
  have h2 : Summable fun e => ‖b e * ζ ^ e‖ := summable_norm_mul_pow hb hζ
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun e => a e * ζ ^ e)
    (g := fun e => b e * ζ ^ e) h1 h2]
  refine tsum_congr fun e => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

def closedUnitBall : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem eq_of_eval_eq_zero_of_norm_sub_lt_one {G : Polynomial Ω} (hG : ∀ i, ‖G.coeff i‖ ≤ 1) {θ r : Ω} (hθ : ‖θ‖ ≤ 1) (hr1 : ‖r‖ ≤ 1)
    (h0 : G.eval θ = 0) (h0' : G.eval r = 0) (hd : ‖(Polynomial.derivative G).eval θ‖ = 1)
    (hr : ‖r - θ‖ < 1) : r = θ := by
  obtain ⟨q, hq, he⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.exists_eval_eq_add_derivative_add_sq_mul (S := closedUnitBall) (P := G) (fun i => hG i)
    (a := r) (b := θ) hr1 hθ
  rw [h0, h0', zero_add] at he
  by_contra hne
  have hq' : ‖q‖ ≤ 1 := hq
  have h1 : (Polynomial.derivative G).eval θ + (r - θ) * q = 0 := by
    have : (r - θ) * ((Polynomial.derivative G).eval θ + (r - θ) * q) = 0 := by
      rw [he]; ring
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have h2 : ‖(r - θ) * q‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hq') hr
  have : ‖(Polynomial.derivative G).eval θ‖ = ‖(r - θ) * q‖ := by
    rw [eq_neg_of_add_eq_zero_left h1, norm_neg]
  linarith

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients
