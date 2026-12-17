import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeightedCoeffsBounded

open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {σ : Type*}

def HasOrderGE (d : ℕ) (f : MvPowerSeries σ K) : Prop := ∀ n : σ →₀ ℕ, n.degree < d → MvPowerSeries.coeff n f = 0

lemma hasOrderGE_mul {a b : ℕ} {f g : MvPowerSeries σ K} (hf : HasOrderGE a f) (hg : HasOrderGE b g) :
    HasOrderGE (a + b) (f * g) := fun n hn => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.1.degree + x.2.degree = n.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma hasOrderGE_zero (f : MvPowerSeries σ K) : HasOrderGE 0 f := fun n hn => absurd hn (Nat.not_lt_zero _)

lemma hasOrderGE_sub_truncate (d : ℕ) (f : MvPowerSeries σ K) : HasOrderGE d (f - truncate d f) := fun n hn => by
  rw [map_sub, coeff_truncate, if_pos hn, sub_self]

lemma coeff_mul_of_hasOrderGE {d : ℕ} (hd : 1 ≤ d) (g t : MvPowerSeries σ K) (ht : HasOrderGE d t)
    (n : σ →₀ ℕ) (hn : n.degree = d) :
    MvPowerSeries.coeff n (g * t) = MvPowerSeries.constantCoeff g * MvPowerSeries.coeff n t := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
  · simp
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hsum : x.1.degree + x.2.degree = n.degree := by rw [← map_add, hx]
    by_cases h2 : x.2.degree < d
    · rw [ht _ h2, mul_zero]
    · exfalso
      have h1 : x.1.degree = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at h1
      apply hne
      rw [h1, zero_add] at hx
      exact Prod.ext h1 hx
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add n)) h

lemma coeff_eval_add_of_hasOrderGE (P : Polynomial (MvPowerSeries σ K)) (y t : MvPowerSeries σ K) {d : ℕ}
    (hd : 1 ≤ d) (ht : HasOrderGE d t) (n : σ →₀ ℕ) (hn : n.degree = d) :
    MvPowerSeries.coeff n (P.eval (y + t)) = MvPowerSeries.coeff n (P.eval y) +
      MvPowerSeries.constantCoeff (P.derivative.eval y) * MvPowerSeries.coeff n t := by
  obtain ⟨k, hk⟩ := P.binomExpansion y t
  rw [hk, map_add, map_add, coeff_mul_of_hasOrderGE hd _ _ ht n hn]
  have h2 : HasOrderGE (0 + (d + d)) (k * t ^ 2) :=
    hasOrderGE_mul (hasOrderGE_zero k) (by rw [pow_two]; exact hasOrderGE_mul ht ht)
  rw [h2 n (by omega), add_zero]

lemma constantCoeff_eval (P : Polynomial (MvPowerSeries σ K)) (y : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff (P.eval y) =
      (P.map MvPowerSeries.constantCoeff).eval (MvPowerSeries.constantCoeff y) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

lemma constantCoeff_truncate {d : ℕ} (hd : 1 ≤ d) (f : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff (truncate d f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_truncate, if_pos (by simp; omega)]

lemma valuation_natCast_le_one (i : ℕ) : v (i : K) ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih => push_cast; exact (v.map_add _ _).trans (max_le ih (by simp))

noncomputable def taylorRemainder (x s : MvPowerSeries σ K) (i : ℕ) : MvPowerSeries σ K :=
  (x + s) ^ i - x ^ i - (i : MvPowerSeries σ K) * x ^ (i - 1) * s

lemma taylorRemainder_succ (x s : MvPowerSeries σ K) (i : ℕ) :
    taylorRemainder x s (i + 1) = (x + s) * taylorRemainder x s i + (i : MvPowerSeries σ K) * x ^ (i - 1) * s ^ 2 := by
  unfold taylorRemainder
  rcases i with _ | j
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

lemma weightedCoeffsBounded_taylorRemainder {ρ R δ : ℝ≥0} (hρ : 0 < ρ) {x s : MvPowerSeries σ K} (hx : WeightedCoeffsBounded v ρ R x)
    (hs : WeightedCoeffsBounded v ρ δ s) (hδ : δ ≤ 1) (hR : 1 ≤ R) (i : ℕ) : WeightedCoeffsBounded v ρ (R ^ i * δ ^ 2) (taylorRemainder x s i) := by
  induction i with
  | zero => simp [taylorRemainder]; exact weightedCoeffsBounded_zero _ _
  | succ i ih =>
    rw [taylorRemainder_succ]
    have hxs : WeightedCoeffsBounded v ρ R (x + s) := weightedCoeffsBounded_add hx (weightedCoeffsBounded_mono hs (hδ.trans hR))
    refine weightedCoeffsBounded_add (weightedCoeffsBounded_mono (weightedCoeffsBounded_mul hρ hxs ih) (le_of_eq (by ring))) ?_
    have hi : WeightedCoeffsBounded v ρ 1 (i : MvPowerSeries σ K) := by
      have e : (i : MvPowerSeries σ K) = MvPowerSeries.C (i : K) :=
        (map_natCast MvPowerSeries.C i).symm
      rw [e]; exact weightedCoeffsBounded_mono (weightedCoeffsBounded_C ρ _) (valuation_natCast_le_one (v := v) i)
    refine weightedCoeffsBounded_mono (weightedCoeffsBounded_mul hρ (weightedCoeffsBounded_mul hρ hi (weightedCoeffsBounded_pow hρ hx (i - 1))) (weightedCoeffsBounded_pow hρ hs 2)) ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega : i - 1 ≤ i + 1))
      (by positivity)

end Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries
