import Desingularization.LogResolution.ContractionFlows.PolynomialClosure
open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

namespace CoefficientSeriesLimit
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {ι : P →+* Q}

lemma norm_coeff_mul_pow_le_norm_eval₂ [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (W : P[X])
    (n : ℕ) : ‖W.coeff n‖ * ‖π‖ ^ n ≤ ‖W.eval₂ ι (ι π * T)‖ := by
  have e : W.eval₂ ι (ι π * T) = (W.comp (C π * X)).eval₂ ι T := by
    rw [eval₂_comp]; simp
  rw [e, hT.norm_eval₂_eq_gaussNorm hι]
  have hc : (W.comp (C π * X)).coeff n = W.coeff n * π ^ n := by
    rw [comp_C_mul_X_coeff]
  calc ‖W.coeff n‖ * ‖π‖ ^ n = ‖(W.comp (C π * X)).coeff n‖ := by rw [hc, norm_mul, norm_pow]
    _ ≤ _ := norm_coeff_le_gaussNorm _ n

lemma hasSum_coeff_mul_pow_eval (W : P[X]) (t : P) : HasSum (fun n => W.coeff n * t ^ n) (W.eval t) := by
  rw [eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn), zero_mul]

lemma exists_seq_eval₂_approx_of_mem_polynomialClosure {t z : Q} (hz : z ∈ polynomialClosure ι t) :
    ∃ W : ℕ → P[X], ∀ k, ‖z - (W k).eval₂ ι t‖ < 1 / ((k : ℝ) + 1) := by
  choose W hW using fun k : ℕ => exists_norm_sub_eval₂_lt_of_mem_polynomialClosure ι hz (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  exact ⟨W, hW⟩

variable [IsAlgClosed P]

lemma norm_coeff_sub_mul_pow_le_max (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (z : Q) (V W : P[X])
    (n : ℕ) : ‖V.coeff n - W.coeff n‖ * ‖π‖ ^ n ≤
      max ‖z - V.eval₂ ι (ι π * T)‖ ‖z - W.eval₂ ι (ι π * T)‖ := by
  have h := norm_coeff_mul_pow_le_norm_eval₂ hι hT π (W - V) n
  rw [coeff_sub, eval₂_sub] at h
  have e : W.eval₂ ι (ι π * T) - V.eval₂ ι (ι π * T) =
      (z - V.eval₂ ι (ι π * T)) - (z - W.eval₂ ι (ι π * T)) := by ring
  rw [e, ← norm_neg (W.coeff n - V.coeff n), neg_sub] at h
  refine h.trans ?_
  rw [sub_eq_add_neg (z - V.eval₂ ι (ι π * T))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [norm_neg])

lemma cauchySeq_coeff [CompleteSpace P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P)
    (hπ : 1 ≤ ‖π‖) {z : Q} {W : ℕ → P[X]}
    (hW : ∀ k, ‖z - (W k).eval₂ ι (ι π * T)‖ < 1 / ((k : ℝ) + 1)) (n : ℕ) :
    CauchySeq (fun k => (W k).coeff n) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have h1 := norm_coeff_sub_mul_pow_le_max hι hT π z (W k) (W N) n
  have hp : 1 ≤ ‖π‖ ^ n := one_le_pow₀ hπ
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hkN : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc ‖(W k).coeff n - (W N).coeff n‖ ≤ ‖(W k).coeff n - (W N).coeff n‖ * ‖π‖ ^ n :=
        le_mul_of_one_le_right (norm_nonneg _) hp
    _ ≤ _ := h1
    _ < 1 / ((N : ℝ) + 1) := max_lt ((hW k).trans_le hkN) (hW N)
    _ < ε := hN

lemma norm_lim_sub_coeff_mul_pow_le (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) {z : Q} {W : ℕ → P[X]}
    (hW : ∀ k, ‖z - (W k).eval₂ ι (ι π * T)‖ < 1 / ((k : ℝ) + 1)) {c : P} {n : ℕ}
    (hc : Tendsto (fun k => (W k).coeff n) atTop (𝓝 c)) (V : P[X]) :
    ‖c - V.coeff n‖ * ‖π‖ ^ n ≤ ‖z - V.eval₂ ι (ι π * T)‖ := by
  have hl : Tendsto (fun k => ‖(W k).coeff n - V.coeff n‖ * ‖π‖ ^ n) atTop
      (𝓝 (‖c - V.coeff n‖ * ‖π‖ ^ n)) := ((hc.sub_const _).norm).mul_const _
  have hr : Tendsto (fun k : ℕ => ‖z - V.eval₂ ι (ι π * T)‖ + 1 / ((k : ℝ) + 1)) atTop
      (𝓝 (‖z - V.eval₂ ι (ι π * T)‖ + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hr
  refine le_of_tendsto_of_tendsto' hl hr fun k => ?_
  refine (norm_coeff_sub_mul_pow_le_max hι hT π z (W k) V n).trans (max_le ?_ ?_)
  · exact (hW k).le.trans (le_add_of_nonneg_left (norm_nonneg _))
  · exact le_add_of_nonneg_right (by positivity)

end CoefficientSeriesLimit

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {ι : P →+* Q}

theorem exists_series_of_mem_polynomialClosure [IsAlgClosed P] [CompleteSpace P] [CompleteSpace Q] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q}
    (hT : IsGaussPoint ι T) (π : P) (hπ : 1 ≤ ‖π‖) {z : Q} (hz : z ∈ polynomialClosure ι (ι π * T)) :
    ∃ c : ℕ → P, (∀ n, ‖c n‖ * ‖π‖ ^ n ≤ ‖z‖) ∧ ∀ t : P, ‖t‖ < ‖π‖ →
      Summable (fun n => c n * t ^ n) ∧
      ∀ W : P[X], ‖∑' n, c n * t ^ n - W.eval t‖ ≤ ‖z - W.eval₂ ι (ι π * T)‖ := by
  obtain ⟨W, hW⟩ := CoefficientSeriesLimit.exists_seq_eval₂_approx_of_mem_polynomialClosure hz
  have hlim : ∀ n, Tendsto (fun k => (W k).coeff n) atTop
      (𝓝 (limUnder atTop fun k => (W k).coeff n)) :=
    fun n => (CoefficientSeriesLimit.cauchySeq_coeff hι hT π hπ hW n).tendsto_limUnder
  have key : ∀ (V : P[X]) n, ‖(limUnder atTop fun k => (W k).coeff n) - V.coeff n‖ * ‖π‖ ^ n ≤
      ‖z - V.eval₂ ι (ι π * T)‖ := fun V n => CoefficientSeriesLimit.norm_lim_sub_coeff_mul_pow_le hι hT π hW (hlim n) V
  have hb : ∀ n, ‖(limUnder atTop fun k => (W k).coeff n)‖ * ‖π‖ ^ n ≤ ‖z‖ := fun n => by
    simpa using key 0 n
  refine ⟨fun n => limUnder atTop fun k => (W k).coeff n, hb, fun t ht => ?_⟩
  have hπ0 : 0 < ‖π‖ := zero_lt_one.trans_le hπ
  have hsum : Summable (fun n => (limUnder atTop fun k => (W k).coeff n) * t ^ n) := by
    refine Summable.of_norm_bounded (g := fun n => ‖z‖ * (‖t‖ / ‖π‖) ^ n)
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hπ0).2 ht)).mul_left _)
      fun n => ?_
    rw [norm_mul, norm_pow, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc _ = (‖(limUnder atTop fun k => (W k).coeff n)‖ * ‖π‖ ^ n) * ‖t‖ ^ n := by ring
      _ ≤ ‖z‖ * ‖t‖ ^ n := mul_le_mul_of_nonneg_right (hb n) (by positivity)
  refine ⟨hsum, fun V => ?_⟩
  have hs := hsum.hasSum.sub (CoefficientSeriesLimit.hasSum_coeff_mul_pow_eval V t)
  rw [← hs.tsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (norm_nonneg _) fun n => ?_
  rw [← sub_mul, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.le n)
    (norm_nonneg _)).trans (key V n)

end

theorem eq_zero_of_forall_hasSum_zero {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (d : ℕ → P)
    {C : ℝ} (hd : ∀ n, ‖d n‖ ≤ C) (h : ∀ t : P, ‖t‖ < 1 → HasSum (fun n => d n * t ^ n) 0) :
    d = 0 := by
  classical
  by_contra hne
  have hex : ∃ n, d n ≠ 0 := by
    by_contra h'; push Not at h'; exact hne (funext h')
  have hn0 : d (Nat.find hex) ≠ 0 := Nat.find_spec hex
  have hlt : ∀ m < Nat.find hex, d m = 0 := fun m hm => by
    simpa using Nat.find_min hex hm
  have hC : 0 ≤ C := (norm_nonneg _).trans (hd 0)
  have ha : 0 < ‖d (Nat.find hex)‖ := norm_pos_iff.2 hn0
  have hr0 : 0 < min (1 / 2 : ℝ) (‖d (Nat.find hex)‖ / (2 * (C + 1))) :=
    lt_min (by norm_num) (by positivity)
  have hr1 : min (1 / 2 : ℝ) (‖d (Nat.find hex)‖ / (2 * (C + 1))) < 1 :=
    (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨t, ht⟩ := hP _ hr0.le
  have hs := (hasSum_nat_add_iff' (Nat.find hex + 1)).2 (h t (by rw [ht]; exact hr1))
  have hsum0 : ∑ i ∈ Finset.range (Nat.find hex + 1), d i * t ^ i =
      d (Nat.find hex) * t ^ Nat.find hex := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
      rw [hlt i (Finset.mem_range.1 hi), zero_mul]), zero_add]
  rw [hsum0, zero_sub] at hs
  set r := min (1 / 2 : ℝ) (‖d (Nat.find hex)‖ / (2 * (C + 1))) with hr
  set n0 := Nat.find hex
  set a := ‖d n0‖
  have hb : ‖d n0 * t ^ n0‖ ≤ C * r ^ (n0 + 1) := by
    rw [← norm_neg, ← hs.tsum_eq]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun n => ?_
    rw [norm_mul, norm_pow, ht]
    exact mul_le_mul (hd _) (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) (by positivity) hC
  have hb' : a * r ^ n0 ≤ (C * r) * r ^ n0 := by
    rw [norm_mul, norm_pow, ht] at hb
    calc a * r ^ n0 ≤ C * r ^ (n0 + 1) := hb
      _ = (C * r) * r ^ n0 := by ring
  have h2 : a ≤ C * r := le_of_mul_le_mul_right hb' (by positivity)
  have h3 : C * r ≤ C * (a / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
  have h4 : C * (a / (2 * (C + 1))) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition
