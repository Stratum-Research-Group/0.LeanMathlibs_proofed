import Desingularization.LogResolution.StableChartRefinement.ToricRefinementTower
import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartSeriesEvaluation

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

open Finset in
theorem tsum_antidiagonal_mul_pow_eq_mul [CompleteSpace Ω] {a b : ℕ → Ω} {ζ : Ω} (ha : ∀ e, ‖a e‖ ≤ 1) (hb : ∀ e, ‖b e‖ ≤ 1)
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

end Desingularization.LogResolution.PushedBall.ChartSeriesEvaluation
