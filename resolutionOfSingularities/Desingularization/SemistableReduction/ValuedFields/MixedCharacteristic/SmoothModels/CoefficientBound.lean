import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.CloseRootsAlgebraicClosure
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.SmoothModelExistence
open scoped NNReal Topology
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
open Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem coeff_le_of_bound {F : PowerSeries Ω} {γ : ℝ≥0} (h : ∀ r : ℝ≥0, r < 1 → HighestTerm w r F 0 γ) (i : ℕ) :
    w (PowerSeries.coeff i F) ≤ γ := by
  by_contra hlt
  rw [not_le] at hlt
  have hc : Continuous fun r : ℝ≥0 => w (PowerSeries.coeff i F) * r ^ i := by fun_prop
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ≥0), γ < w (PowerSeries.coeff i F) * r ^ i :=
    (continuousAt_const.eventually_lt hc.continuousAt (by simpa using hlt)).filter_mono
      nhdsWithin_le_nhds
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  obtain ⟨r, hr1, hr2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact absurd ((h r hr2).2.1 i) (not_le.2 hr1)

theorem eval_trunc_succ (F : PowerSeries Ω) (U : Ω) (N : ℕ) :
    (PowerSeries.trunc (N + 1) F).eval U =
      PowerSeries.coeff 0 F + ∑ i ∈ Finset.range N, PowerSeries.coeff (i + 1) F * U ^ (i + 1) := by
  have key : PowerSeries.trunc (N + 1) F =
      ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (PowerSeries.coeff i F) := by
    ext m
    rw [PowerSeries.coeff_trunc, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' (Finset.range (N + 1)) m]
    simp only [Finset.mem_range]
  rw [key, Polynomial.eval_finsetSum, Finset.sum_range_succ', add_comm]
  simp [Polynomial.eval_monomial]

theorem coeff_zero_close {F : PowerSeries Ω} {g U : Ω} (hg : g ≠ 0) (hU0 : 0 < w U) (hU1 : w U < 1)
    (hco : ∀ i, w (PowerSeries.coeff i F) ≤ w g)
    (hrem : ∀ N : ℕ, ∃ s, w s ≤ 1 ∧ g = (PowerSeries.trunc N F).eval U + U ^ N * s) :
    w (PowerSeries.coeff 0 F - g) ≤ w U * w g := by
  have hg0 : 0 < w g := (w.pos_iff).2 hg
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (mul_pos hU0 hg0) hU1
  obtain ⟨s, hs, e⟩ := hrem (N + 1)
  rw [eval_trunc_succ] at e
  have e1 : PowerSeries.coeff 0 F - g =
      -(∑ i ∈ Finset.range N, PowerSeries.coeff (i + 1) F * U ^ (i + 1)) - U ^ (N + 1) * s := by
    conv_lhs => rw [e]
    ring
  rw [e1]
  refine w.map_sub_le ?_ ?_
  · rw [Valuation.map_neg]
    refine w.map_sum_le (fun i _ => ?_)
    rw [map_mul, map_pow, mul_comm]
    refine mul_le_mul' ?_ (hco _)
    calc w U ^ (i + 1) = w U ^ i * w U := pow_succ _ _
      _ ≤ 1 * w U := by gcongr; exact pow_le_one' hU1.le i
      _ = w U := one_mul _
  · rw [map_mul, map_pow]
    calc w U ^ (N + 1) * w s ≤ w U ^ (N + 1) * 1 := by gcongr
      _ = w U ^ N * w U := by rw [mul_one, pow_succ]
      _ ≤ w U ^ N * 1 := by gcongr
      _ ≤ w U * w g := by rw [mul_one]; exact hN.le

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
