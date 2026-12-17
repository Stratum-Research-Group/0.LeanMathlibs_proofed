import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NewtonRemainder
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {σ : Type*}

structure AdmissibleData (ψ : K →+* MvPowerSeries σ K) (Λ : ℝ≥0) : Prop where
  pos : 0 < Λ
  const : ∀ g, MvPowerSeries.constantCoeff (ψ g) = g
  coeff_mul_pow_degree_lt : ∀ g, g ≠ 0 → ∀ n : σ →₀ ℕ, n ≠ 0 → v (MvPowerSeries.coeff n (ψ g)) * Λ ^ n.degree < v g
  tail : ∀ g, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ n : σ →₀ ℕ, N < n.degree →
    v (MvPowerSeries.coeff n (ψ g)) * Λ ^ n.degree ≤ ε
  alg : ∀ c : k, ∀ n : σ →₀ ℕ, n ≠ 0 → MvPowerSeries.coeff n (ψ (algebraMap k K c)) = 0

def Extension (ψ : K →+* MvPowerSeries σ K) (Λ : ℝ≥0) (g : K) : Prop :=
  ∃ ρ, Λ < ρ ∧ ∃ C, coeffBound v ρ C (ψ g)

variable {v}

lemma coeff_zero_eq (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : AdmissibleData (k := k) v ψ Λ) (g : K) :
    MvPowerSeries.coeff 0 (ψ g) = g := by
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hG.const]

lemma bound_at_point (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : AdmissibleData (k := k) v ψ Λ) (g : K) :
    coeffBound v Λ (v g) (ψ g) := fun n => by
  by_cases hn : n = 0
  · subst hn; simp [coeff_zero_eq ψ hG]
  · by_cases hg : g = 0
    · subst hg; simp
    · exact (hG.coeff_mul_pow_degree_lt g hg n hn).le

lemma exists_margin [Fintype σ] (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : AdmissibleData (k := k) v ψ Λ) {g : K}
    (hg : g ≠ 0) : ∃ a, a < v g ∧ coeffBound v Λ a (ψ g - MvPowerSeries.C g) := by
  classical
  have hvg : 0 < v g := by rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff]; exact hg
  obtain ⟨N, hN⟩ := hG.tail g (v g / 2) (by positivity)
  obtain ⟨S, hS⟩ := exists_finset_degree (σ := σ) N
  let F : (σ →₀ ℕ) → ℝ≥0 := fun n => v (MvPowerSeries.coeff n (ψ g)) * Λ ^ n.degree
  refine ⟨max (v g / 2) ((S.filter (· ≠ 0)).sup F), max_lt (half_lt_self hvg) ?_,
    fun n => ?_⟩
  · rw [Finset.sup_lt_iff hvg]
    intro n hn
    exact hG.coeff_mul_pow_degree_lt g hg n (Finset.mem_filter.1 hn).2
  · rw [map_sub, MvPowerSeries.coeff_C]
    by_cases hn : n = 0
    · subst hn; simp [coeff_zero_eq ψ hG]
    · rw [if_neg hn, sub_zero]
      by_cases hd : n.degree ≤ N
      · exact le_max_of_le_right (Finset.le_sup (f := F) (Finset.mem_filter.2 ⟨hS n hd, hn⟩))
      · exact le_max_of_le_left (hN n (by omega))

lemma isIntegral_add {ψ : K →+* MvPowerSeries σ K} {Λ : ℝ≥0} {g h : K} (hg : Extension v ψ Λ g)
    (hh : Extension v ψ Λ h) : Extension v ψ Λ (g + h) := by
  obtain ⟨ρ, hρ, C, hC⟩ := hg
  obtain ⟨ρ', hρ', C', hC'⟩ := hh
  refine ⟨min ρ ρ', lt_min hρ hρ', max C C', ?_⟩
  rw [map_add]
  exact bound_add (bound_mono (bound_antitone hC (min_le_left _ _)) (le_max_left _ _))
    (bound_mono (bound_antitone hC' (min_le_right _ _)) (le_max_right _ _))

lemma isIntegral_mul {ψ : K →+* MvPowerSeries σ K} {Λ : ℝ≥0} (hΛ : 0 < Λ) {g h : K}
    (hg : Extension v ψ Λ g) (hh : Extension v ψ Λ h) : Extension v ψ Λ (g * h) := by
  obtain ⟨ρ, hρ, C, hC⟩ := hg
  obtain ⟨ρ', hρ', C', hC'⟩ := hh
  refine ⟨min ρ ρ', lt_min hρ hρ', C * C', ?_⟩
  rw [map_mul]
  exact bound_mul (hΛ.trans (lt_min hρ hρ')) (bound_antitone hC (min_le_left _ _))
    (bound_antitone hC' (min_le_right _ _))

lemma isIntegral_neg {ψ : K →+* MvPowerSeries σ K} {Λ : ℝ≥0} {g : K} (hg : Extension v ψ Λ g) :
    Extension v ψ Λ (-g) := by
  obtain ⟨ρ, hρ, C, hC⟩ := hg
  exact ⟨ρ, hρ, C, by rw [map_neg]; exact bound_neg hC⟩

lemma isIntegral_algebraMap (ψ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} (hG : AdmissibleData (k := k) v ψ Λ) (c : k) :
    Extension v ψ Λ (algebraMap k K c) := by
  refine ⟨Λ + 1, by simp, v (algebraMap k K c), fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; simp [coeff_zero_eq ψ hG]
  · rw [hG.alg c n hn]; simp

lemma isIntegral_finset_sum {ι : Type*} (s : Finset ι) {ψ : K →+* MvPowerSeries σ K} {Λ : ℝ≥0} (g : ι → K)
    (h : ∀ i ∈ s, Extension v ψ Λ (g i)) : ∃ ρ, Λ < ρ ∧ ∃ C, ∀ i ∈ s, coeffBound v ρ C (ψ (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Λ + 1, by simp, 0, fun i hi => absurd hi (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨ρ, hρ, C, hC⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ρ', hρ', C', hC'⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min ρ ρ', lt_min hρ hρ', max C C', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact bound_mono (bound_antitone hC' (min_le_right _ _)) (le_max_right _ _)
    · exact bound_mono (bound_antitone (hC i hi) (min_le_left _ _)) (le_max_left _ _)

lemma bound_pow_sub {ρ R t : ℝ≥0} (hρ : 0 < ρ) {x f : MvPowerSeries σ K} (hx : coeffBound v ρ R x)
    (hf : coeffBound v ρ R f) (ht : coeffBound v ρ t (x - f)) (hR : 1 ≤ R) (i : ℕ) :
    coeffBound v ρ (R ^ i * t) (x ^ i - f ^ i) := by
  induction i with
  | zero => simpa using bound_zero ρ (1 * t)
  | succ i ih =>
    have e : x ^ (i + 1) - f ^ (i + 1) = x * (x ^ i - f ^ i) + (x - f) * f ^ i := by ring
    rw [e]
    refine bound_add (bound_mono (bound_mul hρ hx ih) (le_of_eq (by ring))) ?_
    refine bound_mono (bound_mul hρ ht (bound_pow hρ hf i)) ?_
    rw [mul_comm t, pow_succ]
    gcongr
    exact le_mul_of_one_le_right (zero_le) hR

lemma bound_eval_sub {ρ M R t : ℝ≥0} (hρ : 0 < ρ) (P : Polynomial (MvPowerSeries σ K))
    (hM : ∀ i, coeffBound v ρ M (P.coeff i)) {x f : MvPowerSeries σ K} (hx : coeffBound v ρ R x)
    (hf : coeffBound v ρ R f) (ht : coeffBound v ρ t (x - f)) (hR : 1 ≤ R) :
    coeffBound v ρ (M * R ^ P.natDegree * t) (P.eval x - P.eval f) := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  rw [← Finset.sum_sub_distrib]
  refine bound_sum _ _ fun i hi => ?_
  rw [← mul_sub]
  refine bound_mono (bound_mul hρ (hM i) (bound_pow_sub hρ hx hf ht hR i)) ?_
  rw [mul_assoc]
  gcongr
  exact Polynomial.le_natDegree_of_mem_supp i hi

lemma bound_derivative {ρ M : ℝ≥0} (hρ : 0 < ρ) (P : Polynomial (MvPowerSeries σ K))
    (hM : ∀ i, coeffBound v ρ M (P.coeff i)) (i : ℕ) : coeffBound v ρ M (P.derivative.coeff i) := by
  rw [Polynomial.coeff_derivative]
  have e : ((i : MvPowerSeries σ K) + 1) = MvPowerSeries.C ((i : K) + 1) := by simp
  rw [e]
  refine bound_mono (bound_mul hρ (hM (i + 1)) (bound_C ρ _)) ?_
  have : v ((i : K) + 1) ≤ 1 := by
    have := valuation_natCast_le_one (v := v) (i + 1); push_cast at this; exact this
  calc M * v ((i : K) + 1) ≤ M * 1 := by gcongr
    _ = M := mul_one M

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials
