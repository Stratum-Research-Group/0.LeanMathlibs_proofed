import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TaylorRemainder

open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {σ : Type*}

lemma eval_add_sub_eval_sub_derivative_mul_eq_sum (P : Polynomial (MvPowerSeries σ K)) (x s : MvPowerSeries σ K) :
    P.eval (x + s) - P.eval x - P.derivative.eval x * s = P.sum fun i a => a * taylorRemainder x s i := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.derivative_eval]
  unfold Polynomial.sum
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold taylorRemainder; ring

lemma weightedCoeffsBounded_sum_taylorRemainder {ρ M R δ : ℝ≥0} (hρ : 0 < ρ) (P : Polynomial (MvPowerSeries σ K))
    (hM : ∀ i, WeightedCoeffsBounded v ρ M (P.coeff i)) {x s : MvPowerSeries σ K} (hx : WeightedCoeffsBounded v ρ R x)
    (hs : WeightedCoeffsBounded v ρ δ s) (hδ : δ ≤ 1) (hR : 1 ≤ R) :
    WeightedCoeffsBounded v ρ (M * R ^ P.natDegree * δ ^ 2) (P.sum fun i a => a * taylorRemainder x s i) := by
  unfold Polynomial.sum
  refine weightedCoeffsBounded_sum _ _ fun i hi => weightedCoeffsBounded_mono (weightedCoeffsBounded_mul hρ (hM i) (weightedCoeffsBounded_taylorRemainder hρ hx hs hδ hR i)) ?_
  rw [mul_assoc]
  gcongr
  exact Polynomial.le_natDegree_of_mem_supp i hi

theorem coeff_mul_pow_degree_le_of_eval_eq_zero {ρ ε M R δ : ℝ≥0} (hρ : 0 < ρ) (P : Polynomial (MvPowerSeries σ K))
    (f : MvPowerSeries σ K) (hf : P.eval f = 0) (N : ℕ) (Δ : K)
    (hΔdef : MvPowerSeries.constantCoeff (P.derivative.eval (truncate (N + 1) f)) = Δ) (hΔ : Δ ≠ 0)
    (hε : WeightedCoeffsBounded v ρ ε (P.eval (truncate (N + 1) f)))
    (hη : WeightedCoeffsBounded v ρ (v Δ) (P.derivative.eval (truncate (N + 1) f) - MvPowerSeries.C Δ))
    (hM : ∀ i, WeightedCoeffsBounded v ρ M (P.coeff i)) (hR : WeightedCoeffsBounded v ρ R (truncate (N + 1) f)) (hR1 : 1 ≤ R)
    (hδ : δ ≤ 1) (hεδ : ε ≤ v Δ * δ) (hL : M * R ^ P.natDegree * δ ≤ v Δ) :
    ∀ n : σ →₀ ℕ, N < n.degree → v (MvPowerSeries.coeff n f) * ρ ^ n.degree ≤ δ := by
  classical
  suffices H : ∀ d, ∀ n : σ →₀ ℕ, n.degree = d → N < d →
      v (MvPowerSeries.coeff n f) * ρ ^ n.degree ≤ δ by
    intro n hn; exact H _ n rfl hn
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro n hnd hNd
  set x := truncate (N + 1) f with hx
  set s := truncate d f - x with hsdef
  have hs : WeightedCoeffsBounded v ρ δ s := fun m => by
    rw [hsdef, hx, map_sub, coeff_truncate, coeff_truncate]
    split_ifs with h1 h2 h2
    · simp
    · rw [sub_zero]; exact ih _ h1 m rfl (by omega)
    · omega
    · simp
  have hvΔ : 0 < v Δ := by rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff]; exact hΔ
  have hcc : MvPowerSeries.constantCoeff (P.derivative.eval (truncate d f)) = Δ := by
    rw [← hΔdef, constantCoeff_eval, constantCoeff_eval, constantCoeff_truncate (by omega),
      constantCoeff_truncate (by omega)]
  have h1 := coeff_eval_add_of_hasOrderGE P (truncate d f) (f - truncate d f) (by omega) (hasOrderGE_sub_truncate d f) n hnd
  rw [add_sub_cancel, hf, hcc, map_sub, coeff_truncate, if_neg (by omega), sub_zero, map_zero] at h1
  have hsplit : P.eval (truncate d f) = (P.eval x + (P.derivative.eval x - MvPowerSeries.C Δ) * s +
      (P.eval (x + s) - P.eval x - P.derivative.eval x * s)) + MvPowerSeries.C Δ * s := by
    rw [hsdef, add_sub_cancel]; ring
  have hCs : MvPowerSeries.coeff n (MvPowerSeries.C Δ * s) = 0 := by
    rw [MvPowerSeries.coeff_C_mul, hsdef, hx, map_sub, coeff_truncate, coeff_truncate, if_neg (by omega),
      if_neg (by omega), sub_zero, mul_zero]
  have hB : WeightedCoeffsBounded v ρ (v Δ * δ) (P.eval x + (P.derivative.eval x - MvPowerSeries.C Δ) * s +
      (P.eval (x + s) - P.eval x - P.derivative.eval x * s)) := by
    refine weightedCoeffsBounded_add (weightedCoeffsBounded_add (weightedCoeffsBounded_mono hε hεδ) (weightedCoeffsBounded_mul hρ hη hs)) ?_
    rw [eval_add_sub_eval_sub_derivative_mul_eq_sum]
    refine weightedCoeffsBounded_mono (weightedCoeffsBounded_sum_taylorRemainder hρ P hM hR hs hδ hR1) ?_
    calc M * R ^ P.natDegree * δ ^ 2 = (M * R ^ P.natDegree * δ) * δ := by ring
      _ ≤ v Δ * δ := by gcongr
  have h2 := hB n
  rw [← add_zero (MvPowerSeries.coeff n _), ← hCs, ← map_add, ← hsplit, hnd] at h2
  have h3 : MvPowerSeries.coeff n (P.eval (truncate d f)) = -(Δ * MvPowerSeries.coeff n f) := by
    rw [eq_neg_iff_add_eq_zero]; exact h1.symm
  rw [h3, Valuation.map_neg, map_mul, mul_assoc] at h2
  rw [hnd]
  exact le_of_mul_le_mul_left h2 hvΔ

end Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries
