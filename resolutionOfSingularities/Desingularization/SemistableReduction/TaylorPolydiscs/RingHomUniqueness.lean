import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorRingHomIsTaylorMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap

section
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R]

lemma norm_le_of_hasSum {ι : Type*} {t : ι → R} {a : R} (hs : HasSum t a) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖t i‖ ≤ C) : ‖a‖ ≤ C := by
  classical
  have hcl : IsClosed {x : R | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
  exact hcl.mem_of_tendsto hs (Eventually.of_forall fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i)

lemma summable_of_norm_le_geometric [CompleteSpace R] {ι : Type*} {t : ι → R} (d : ι → ℕ)
    (hd : ∀ n, {i | d i ≤ n}.Finite) {A ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ i, ‖t i‖ ≤ A * ρ ^ d i) : Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  set A' := max A 0 + 1
  have hA' : 0 < A' := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hA') hρ
  apply (hd N).subset
  intro i hi
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hi ⊢
  by_contra hlt
  push Not at hlt
  have : ‖t i‖ < ε := by
    calc ‖t i‖ ≤ A * ρ ^ d i := h i
      _ ≤ A' * ρ ^ N := mul_le_mul ((le_max_left A 0).trans (by linarith))
          (pow_le_pow_of_le_one hρ0 hρ.le hlt.le) (pow_nonneg hρ0 _) hA'.le
      _ < ε := by rwa [lt_div_iff₀' hA'] at hN
  exact absurd hi (not_le.2 this)

lemma norm_pow_le_pow_of_norm_le (h1 : ‖(1 : R)‖ ≤ 1) {z : R} {c : ℝ} (hc : 0 ≤ c) (hz : ‖z‖ ≤ c) (n : ℕ) :
    ‖z ^ n‖ ≤ c ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hz (norm_nonneg _) (pow_nonneg hc _))

lemma norm_prod_le_prod_of_norm_le (h1 : ‖(1 : R)‖ ≤ 1) {ι : Type*} (s : Finset ι) (g : ι → R) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i ∈ s, ‖g i‖ ≤ r i) : ‖∏ i ∈ s, g i‖ ≤ ∏ i ∈ s, r i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (norm_mul_le _ _).trans (mul_le_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) (hr a))

lemma norm_finsupp_prod_pow_le {σ : Type} (h1 : ‖(1 : R)‖ ≤ 1) {z : σ → R} {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ m, ‖z m‖ ≤ c) (I : σ →₀ ℕ) : ‖I.prod fun m e => z m ^ e‖ ≤ c ^ I.degree := by
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
  exact norm_prod_le_prod_of_norm_le h1 _ _ _ (fun _ => pow_nonneg hc _)
    fun m _ => norm_pow_le_pow_of_norm_le h1 hc (hz m) _
end

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable (u : σ → E)

lemma ringHom_eq_of_norm_sub_le_of_eq_on_basis (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {R : Type u} [NormedCommRing R] [IsUltrametricDist R] (φ : E →+* R)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (φ' : E →+* R) (c : ℝ) (hc : c < 1)
    (hd : ∀ x, ‖φ' x - φ x‖ ≤ c * ‖x‖) (hum : ∀ m, φ' (u m) = φ (u m)) : φ' = φ := by
  by_cases hR : Subsingleton R
  · ext x; exact Subsingleton.elim _ _
  rw [not_subsingleton_iff_nontrivial] at hR
  have : CharP R p := charP_of_injective_ringHom φ.injective p
  have hc0 : 0 ≤ c := by simpa using hd 1
  have hmon : ∀ e : σ → ℕ, φ' (basisMonomial u e) = φ (basisMonomial u e) := fun e => by
    simp [basisMonomial, map_prod, map_pow, hum]
  have key : ∀ N x, ‖φ' x - φ x‖ ≤ c ^ p ^ (N + 1) * ‖x‖ := by
    intro N x
    have hx := sum_basisMonomial_mul_levelComponents_pow u hu N x
    have hsum : φ' x - φ x = ∑ I, φ (basisMonomial u fun m => (I m : ℕ)) *
        (φ' (levelComponents u hu N x I) - φ (levelComponents u hu N x I)) ^ p ^ (N + 1) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_mul, map_pow]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, sub_pow_char_pow, mul_sub]
    rw [hsum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
    have h1 : ‖φ (basisMonomial u fun m => (I m : ℕ))‖ ≤ 1 := (hφ _).trans ((isOrthonormalPowBasis_boxBasis_pow_succ hu N).le1 I)
    have h2 := (isOrthonormalPowBasis_boxBasis_pow_succ hu N).orth (levelComponents u hu N x) I
    rw [← sum_boxBasis_mul_levelComponents_pow] at h2
    have hq : 0 < p ^ (N + 1) := pow_pos hp.out.pos _
    calc ‖φ (basisMonomial u fun m => (I m : ℕ)) *
          (φ' (levelComponents u hu N x I) - φ (levelComponents u hu N x I)) ^ p ^ (N + 1)‖
        ≤ 1 * ‖φ' (levelComponents u hu N x I) - φ (levelComponents u hu N x I)‖ ^ p ^ (N + 1) :=
          (norm_mul_le _ _).trans (mul_le_mul h1 (norm_pow_le' _ hq) (norm_nonneg _) zero_le_one)
      _ ≤ 1 * (c * ‖levelComponents u hu N x I‖) ^ p ^ (N + 1) := by gcongr; exact hd _
      _ = c ^ p ^ (N + 1) * ‖levelComponents u hu N x I‖ ^ p ^ (N + 1) := by rw [one_mul, mul_pow]
      _ ≤ c ^ p ^ (N + 1) * ‖x‖ := by gcongr
  ext x
  have hlim : Tendsto (fun N : ℕ => c ^ N * ‖x‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul_const ‖x‖
  have hle : ‖φ' x - φ x‖ ≤ 0 := ge_of_tendsto' hlim fun N => (key N x).trans (by
    refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc.le ?_) (norm_nonneg _)
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ N)))
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))

end Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap
