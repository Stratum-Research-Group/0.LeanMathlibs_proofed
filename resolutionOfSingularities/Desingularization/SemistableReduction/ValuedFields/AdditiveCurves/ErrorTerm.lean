import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TruncatedCoefficientBound
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {σ : Type*}

def orderFunction (d : ℕ) (f : MvPowerSeries σ K) : Prop := ∀ n : σ →₀ ℕ, n.degree < d → MvPowerSeries.coeff n f = 0

lemma order_mul {a b : ℕ} {f g : MvPowerSeries σ K} (hf : orderFunction a f) (hg : orderFunction b g) :
    orderFunction (a + b) (f * g) := fun n hn => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.1.degree + x.2.degree = n.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma order_zero (f : MvPowerSeries σ K) : orderFunction 0 f := fun n hn => absurd hn (Nat.not_lt_zero _)

lemma order_sub_trunc (d : ℕ) (f : MvPowerSeries σ K) : orderFunction d (f - trace d f) := fun n hn => by
  rw [map_sub, coeff_trunc, if_pos hn, sub_self]

lemma coeff_mul_order {d : ℕ} (hd : 1 ≤ d) (g t : MvPowerSeries σ K) (ht : orderFunction d t)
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
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add n)) h

lemma coeff_eval_succ (P : Polynomial (MvPowerSeries σ K)) (y t : MvPowerSeries σ K) {d : ℕ}
    (hd : 1 ≤ d) (ht : orderFunction d t) (n : σ →₀ ℕ) (hn : n.degree = d) :
    MvPowerSeries.coeff n (P.eval (y + t)) = MvPowerSeries.coeff n (P.eval y) +
      MvPowerSeries.constantCoeff (P.derivative.eval y) * MvPowerSeries.coeff n t := by
  obtain ⟨k, hk⟩ := P.binomExpansion y t
  rw [hk, map_add, map_add, coeff_mul_order hd _ _ ht n hn]
  have h2 : orderFunction (0 + (d + d)) (k * t ^ 2) :=
    order_mul (order_zero k) (by rw [pow_two]; exact order_mul ht ht)
  rw [h2 n (by omega), add_zero]

lemma constantCoeff_eval (P : Polynomial (MvPowerSeries σ K)) (y : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff (P.eval y) =
      (P.map MvPowerSeries.constantCoeff).eval (MvPowerSeries.constantCoeff y) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

lemma constantCoeff_trunc {d : ℕ} (hd : 1 ≤ d) (f : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff (trace d f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_trunc, if_pos (by simp; omega)]

lemma valuation_natCast_le_one (i : ℕ) : v (i : K) ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

noncomputable def errorTerm (x s : MvPowerSeries σ K) (i : ℕ) : MvPowerSeries σ K :=
  (x + s) ^ i - x ^ i - (i : MvPowerSeries σ K) * x ^ (i - 1) * s

lemma error_succ (x s : MvPowerSeries σ K) (i : ℕ) :
    errorTerm x s (i + 1) = (x + s) * errorTerm x s i + (i : MvPowerSeries σ K) * x ^ (i - 1) * s ^ 2 := by
  unfold errorTerm
  rcases i with _ | j
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

lemma bound_error {ρ R δ : ℝ≥0} (hρ : 0 < ρ) {x s : MvPowerSeries σ K} (hx : coeffBound v ρ R x)
    (hs : coeffBound v ρ δ s) (hδ : δ ≤ 1) (hR : 1 ≤ R) (i : ℕ) : coeffBound v ρ (R ^ i * δ ^ 2) (errorTerm x s i) := by
  induction i with
  | zero =>
    simp [errorTerm]
    exact bound_zero _ _
  | succ i ih =>
    rw [error_succ]
    have hxs : coeffBound v ρ R (x + s) := bound_add hx (bound_mono hs (hδ.trans hR))
    refine bound_add (bound_mono (bound_mul hρ hxs ih) (le_of_eq (by ring))) ?_
    have hi : coeffBound v ρ 1 (i : MvPowerSeries σ K) := by
      have e : (i : MvPowerSeries σ K) = MvPowerSeries.C (i : K) :=
        (map_natCast MvPowerSeries.C i).symm
      rw [e]
      exact bound_mono (bound_C ρ _) (valuation_natCast_le_one (v := v) i)
    refine bound_mono (bound_mul hρ (bound_mul hρ hi (bound_pow hρ hx (i - 1))) (bound_pow hρ hs 2)) ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hR (by omega : i - 1 ≤ i + 1)) (by positivity)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials
