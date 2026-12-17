import Mathlib

open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) {σ : Type*}

def WeightedCoeffsBounded (ρ C : ℝ≥0) (f : MvPowerSeries σ K) : Prop :=
  ∀ n, v (MvPowerSeries.coeff n f) * ρ ^ n.degree ≤ C

variable {v}

lemma weightedCoeffsBounded_zero (ρ C : ℝ≥0) : WeightedCoeffsBounded v ρ C (0 : MvPowerSeries σ K) := fun n => by simp

lemma weightedCoeffsBounded_mono {ρ C C' : ℝ≥0} {f : MvPowerSeries σ K} (h : WeightedCoeffsBounded v ρ C f) (hC : C ≤ C') :
    WeightedCoeffsBounded v ρ C' f := fun n => (h n).trans hC

lemma weightedCoeffsBounded_of_radius_le {ρ ρ₁ C : ℝ≥0} {f : MvPowerSeries σ K} (h : WeightedCoeffsBounded v ρ C f) (hρ : ρ₁ ≤ ρ) :
    WeightedCoeffsBounded v ρ₁ C f := fun n =>
  le_trans (by gcongr) (h n)

lemma weightedCoeffsBounded_add {ρ C : ℝ≥0} {f g : MvPowerSeries σ K} (hf : WeightedCoeffsBounded v ρ C f) (hg : WeightedCoeffsBounded v ρ C g) :
    WeightedCoeffsBounded v ρ C (f + g) := fun n => by
  rw [map_add]
  calc v (MvPowerSeries.coeff n f + MvPowerSeries.coeff n g) * ρ ^ n.degree
      ≤ max (v (MvPowerSeries.coeff n f)) (v (MvPowerSeries.coeff n g)) * ρ ^ n.degree :=
        by gcongr; exact v.map_add _ _
    _ = max (v (MvPowerSeries.coeff n f) * ρ ^ n.degree) (v (MvPowerSeries.coeff n g) * ρ ^ n.degree) :=
        max_mul_of_nonneg _ _ (by positivity)
    _ ≤ C := max_le (hf n) (hg n)

lemma weightedCoeffsBounded_neg {ρ C : ℝ≥0} {f : MvPowerSeries σ K} (hf : WeightedCoeffsBounded v ρ C f) : WeightedCoeffsBounded v ρ C (-f) := fun n => by
  rw [map_neg, Valuation.map_neg]; exact hf n

lemma weightedCoeffsBounded_sub {ρ C : ℝ≥0} {f g : MvPowerSeries σ K} (hf : WeightedCoeffsBounded v ρ C f) (hg : WeightedCoeffsBounded v ρ C g) :
    WeightedCoeffsBounded v ρ C (f - g) := by rw [sub_eq_add_neg]; exact weightedCoeffsBounded_add hf (weightedCoeffsBounded_neg hg)

lemma weightedCoeffsBounded_sum {ι : Type*} (s : Finset ι) {ρ C : ℝ≥0} (f : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, WeightedCoeffsBounded v ρ C (f i)) : WeightedCoeffsBounded v ρ C (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffsBounded_zero ρ C
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedCoeffsBounded_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma weightedCoeffsBounded_C (ρ : ℝ≥0) (a : K) : WeightedCoeffsBounded v ρ (v a) (MvPowerSeries.C (σ := σ) a) := fun n => by
  classical
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

lemma weightedCoeffsBounded_one (ρ : ℝ≥0) : WeightedCoeffsBounded v ρ 1 (1 : MvPowerSeries σ K) := by
  simpa using weightedCoeffsBounded_C (v := v) (σ := σ) ρ 1

lemma weightedCoeffsBounded_mul {ρ C D : ℝ≥0} (hρ : 0 < ρ) {f g : MvPowerSeries σ K} (hf : WeightedCoeffsBounded v ρ C f)
    (hg : WeightedCoeffsBounded v ρ D g) : WeightedCoeffsBounded v ρ (C * D) (f * g) := fun n => by
  classical
  rw [MvPowerSeries.coeff_mul, ← le_div_iff₀ (pow_pos hρ _)]
  refine v.map_sum_le fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ (pow_pos hρ _), map_mul, ← hx, map_add, pow_add]
  calc v (MvPowerSeries.coeff x.1 f) * v (MvPowerSeries.coeff x.2 g) * (ρ ^ x.1.degree * ρ ^ x.2.degree)
      = (v (MvPowerSeries.coeff x.1 f) * ρ ^ x.1.degree) * (v (MvPowerSeries.coeff x.2 g) * ρ ^ x.2.degree) := by ring
    _ ≤ C * D := mul_le_mul' (hf _) (hg _)

lemma weightedCoeffsBounded_pow {ρ C : ℝ≥0} (hρ : 0 < ρ) {f : MvPowerSeries σ K} (hf : WeightedCoeffsBounded v ρ C f) (i : ℕ) :
    WeightedCoeffsBounded v ρ (C ^ i) (f ^ i) := by
  induction i with
  | zero => simpa using weightedCoeffsBounded_one (v := v) (σ := σ) ρ
  | succ i ih => rw [pow_succ, pow_succ]; exact weightedCoeffsBounded_mul hρ ih hf

lemma weightedCoeffsBounded_eval {ρ M R : ℝ≥0} (hρ : 0 < ρ) (Q : Polynomial (MvPowerSeries σ K))
    (hQ : ∀ i, WeightedCoeffsBounded v ρ M (Q.coeff i)) {x : MvPowerSeries σ K} (hx : WeightedCoeffsBounded v ρ R x) (hR : 1 ≤ R) :
    WeightedCoeffsBounded v ρ (M * R ^ Q.natDegree) (Q.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  refine weightedCoeffsBounded_sum _ _ fun i hi => ?_
  refine weightedCoeffsBounded_mono (weightedCoeffsBounded_mul hρ (hQ i) (weightedCoeffsBounded_pow hρ hx i)) ?_
  have := pow_le_pow_right₀ hR (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)); gcongr

noncomputable def truncate (d : ℕ) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun n => if n.degree < d then MvPowerSeries.coeff n f else 0

lemma coeff_truncate (d : ℕ) (f : MvPowerSeries σ K) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (truncate d f) = if n.degree < d then MvPowerSeries.coeff n f else 0 := rfl

lemma weightedCoeffsBounded_truncate {ρ C : ℝ≥0} {f : MvPowerSeries σ K} (h : WeightedCoeffsBounded v ρ C f) (d : ℕ) : WeightedCoeffsBounded v ρ C (truncate d f) :=
  fun n => by rw [coeff_truncate]; split_ifs; exacts [h n, by simp]

lemma weightedCoeffsBounded_truncate_of_radius_le {ρ ρ' C : ℝ≥0} (hρ : 0 < ρ) (hle : ρ ≤ ρ') {f : MvPowerSeries σ K} (h : WeightedCoeffsBounded v ρ C f)
    (N : ℕ) : WeightedCoeffsBounded v ρ' (C * (ρ' / ρ) ^ N) (truncate (N + 1) f) := fun n => by
  rw [coeff_truncate]
  split_ifs with hn
  · have h1 : 1 ≤ ρ' / ρ := by rw [le_div_iff₀ hρ]; simpa using hle
    have e : ρ' ^ n.degree = ρ ^ n.degree * (ρ' / ρ) ^ n.degree := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hρ.ne')]
    rw [e, ← mul_assoc]
    exact mul_le_mul' (h n) (pow_le_pow_right₀ h1 (Nat.lt_succ_iff.1 hn))
  · simp

lemma weightedCoeffsBounded_sub_truncate {ρ ε : ℝ≥0} {f : MvPowerSeries σ K} (N : ℕ)
    (h : ∀ n, N < n.degree → v (MvPowerSeries.coeff n f) * ρ ^ n.degree ≤ ε) :
    WeightedCoeffsBounded v ρ ε (f - truncate (N + 1) f) := fun n => by
  rw [map_sub, coeff_truncate]
  split_ifs with hn
  · simp
  · rw [sub_zero]; exact h n (by omega)

lemma exists_radius_gt_weightedCoeffsBounded {ρ ρ'' C a b : ℝ≥0} (hρ : 0 < ρ) (h : ρ < ρ'') {f : MvPowerSeries σ K}
    (h1 : WeightedCoeffsBounded v ρ'' C f) (h2 : WeightedCoeffsBounded v ρ a f) (hab : a < b) :
    ∃ ρ', ρ < ρ' ∧ ρ' ≤ ρ'' ∧ WeightedCoeffsBounded v ρ' b f := by
  set q1 : ℝ≥0 := (ρ + ρ'') / 2 with hq1
  have hq1a : ρ < q1 := by rw [hq1, lt_div_iff₀ two_pos]; linarith [h]
  have hq1b : q1 < ρ'' := by rw [hq1, div_lt_iff₀ two_pos]; linarith [h]
  have h0'' : 0 < ρ'' := hρ.trans h
  have hq : q1 / ρ'' < 1 := by rw [div_lt_one h0'']; exact hq1b
  have ht : Filter.Tendsto (fun D : ℕ => C * (q1 / ρ'') ^ D) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hq).const_mul C
  obtain ⟨D, hD⟩ := (ht.eventually (gt_mem_nhds (lt_of_le_of_lt (zero_le : 0 ≤ a) hab))).exists
  have hc : ContinuousAt (fun t : ℝ≥0 => a * (t / ρ) ^ D) ρ := by fun_prop (disch := exact hρ.ne')
  have hv : (fun t : ℝ≥0 => a * (t / ρ) ^ D) ρ < b := by simp [div_self hρ.ne', hab]
  have he := ((eventually_nhdsWithin_of_eventually_nhds (s := Set.Ioi ρ)
    ((hc.eventually (gt_mem_nhds hv)).and (gt_mem_nhds hq1a)))).and self_mem_nhdsWithin
  obtain ⟨ρ', ⟨hb, hρ'q⟩, hρρ'⟩ := he.exists
  have hρρ' : ρ < ρ' := hρρ'
  refine ⟨ρ', hρρ', hρ'q.le.trans hq1b.le, fun n => ?_⟩
  by_cases hn : D ≤ n.degree
  · have e : ρ' ^ n.degree = ρ'' ^ n.degree * (ρ' / ρ'') ^ n.degree := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ h0''.ne')]
    rw [e, ← mul_assoc]
    have hr : ρ' / ρ'' ≤ q1 / ρ'' := by gcongr
    have hr1 : q1 / ρ'' ≤ 1 := hq.le
    calc v (MvPowerSeries.coeff n f) * ρ'' ^ n.degree * (ρ' / ρ'') ^ n.degree
        ≤ C * (q1 / ρ'') ^ D := by
          refine mul_le_mul' (h1 n) ?_
          calc (ρ' / ρ'') ^ n.degree ≤ (q1 / ρ'') ^ n.degree := by gcongr
            _ ≤ (q1 / ρ'') ^ D := pow_le_pow_of_le_one zero_le hr1 hn
      _ ≤ b := hD.le
  · rw [not_le] at hn
    have e : ρ' ^ n.degree = ρ ^ n.degree * (ρ' / ρ) ^ n.degree := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hρ.ne')]
    have h1' : 1 ≤ ρ' / ρ := by rw [le_div_iff₀ hρ]; simpa using hρρ'.le
    rw [e, ← mul_assoc]
    calc v (MvPowerSeries.coeff n f) * ρ ^ n.degree * (ρ' / ρ) ^ n.degree
        ≤ a * (ρ' / ρ) ^ D := mul_le_mul' (h2 n) (pow_le_pow_right₀ h1' hn.le)
      _ ≤ b := hb.le

lemma exists_finset_forall_degree_le_mem [Fintype σ] (N : ℕ) :
    ∃ S : Finset (σ →₀ ℕ), ∀ n : σ →₀ ℕ, n.degree ≤ N → n ∈ S := by
  classical
  refine ⟨Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N), fun n hn => ?_⟩
  rw [Finset.mem_Iic, Finsupp.le_def]
  intro i
  simpa using (Finsupp.le_degree i n).trans hn

end Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries
