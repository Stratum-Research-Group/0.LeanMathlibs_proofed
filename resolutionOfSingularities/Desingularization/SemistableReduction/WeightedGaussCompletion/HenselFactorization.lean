import Desingularization.SemistableReduction.WeightedGaussCompletion.HenselApproximation
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem exists_polynomial_tendsto_coeff (F : ℕ → K[X]) (d : ℕ) (hd : ∀ n, (F n).natDegree ≤ d)
    (hc : ∀ i, ∃ c : K, Tendsto (fun n => (F n).coeff i) atTop (𝓝 c)) :
    ∃ L : K[X], L.natDegree ≤ d ∧ ∀ i, Tendsto (fun n => (F n).coeff i) atTop (𝓝 (L.coeff i)) := by
  choose c hc using hc
  refine ⟨∑ i ∈ Finset.range (d + 1), C (c i) * X ^ i, ?_, fun i => ?_⟩
  · refine (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hi; omega)
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hi : i < d + 1
    · rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb])
        (fun h => absurd (Finset.mem_range.2 hi) h)]
      simpa using hc i
    · rw [Finset.sum_eq_zero (fun b hb => by
        have : i ≠ b := by intro h; subst h; exact hi (Finset.mem_range.1 hb)
        simp [this])]
      have : ∀ n, (F n).coeff i = 0 := fun n =>
        coeff_eq_zero_of_natDegree_lt ((hd n).trans_lt (by omega))
      simp only [this]
      exact tendsto_const_nhds

theorem exists_tendsto_of_norm_sub_le_pow [CompleteSpace K] (c : ℕ → K) {q : ℝ} (hq : q < 1)
    (h : ∀ n, ‖c (n + 1) - c n‖ ≤ q ^ (n + 1)) : ∃ L, Tendsto c atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q q hq fun n => ?_)
  rw [dist_eq_norm, norm_sub_rev, ← pow_succ']
  exact h n

theorem tendsto_coeff_mul {F G : ℕ → K[X]} {A B : K[X]}
    (hF : ∀ i, Tendsto (fun n => (F n).coeff i) atTop (𝓝 (A.coeff i)))
    (hG : ∀ i, Tendsto (fun n => (G n).coeff i) atTop (𝓝 (B.coeff i))) (k : ℕ) :
    Tendsto (fun n => (F n * G n).coeff k) atTop (𝓝 ((A * B).coeff k)) := by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (hF x.1).mul (hG x.2)

theorem exists_monic_factors_of_residue_coprime [CompleteSpace K] (H : Subfield K) (hH : IsClosed (H : Set K)) {g μ₀ ν₀ a b : K[X]}
    (hg : g.Monic) (hμm : μ₀.Monic) (hνm : ν₀.Monic) (hdeg : g.natDegree = μ₀.natDegree + ν₀.natDegree)
    (hgH : CoeffsMem H g) (hμH : CoeffsMem H μ₀) (hνH : CoeffsMem H ν₀) (haH : CoeffsMem H a) (hbH : CoeffsMem H b)
    (hμ₀ : CoeffNormLe μ₀ 1) (hν₀ : CoeffNormLe ν₀ 1) (ha : CoeffNormLe a 1) (hb : CoeffNormLe b 1)
    (he : ∀ i, ‖(g - μ₀ * ν₀).coeff i‖ < 1) (hr : ∀ i, ‖(a * μ₀ + b * ν₀ - 1).coeff i‖ < 1) :
    ∃ μ ν : K[X], μ.Monic ∧ ν.Monic ∧ μ.natDegree = μ₀.natDegree ∧ ν.natDegree = ν₀.natDegree ∧
      CoeffsMem H μ ∧ CoeffsMem H ν ∧ (∀ i, ‖(μ - μ₀).coeff i‖ < 1) ∧ (∀ i, ‖(ν - ν₀).coeff i‖ < 1) ∧
      g = μ * ν := by
  obtain ⟨q1, hq10, hq11, hq1⟩ := exists_coeffNormLe_lt_one _ he
  obtain ⟨q2, hq20, hq21, hq2⟩ := exists_coeffNormLe_lt_one _ hr
  set q := max q1 q2
  have hq0 : 0 ≤ q := le_max_of_le_left hq10
  have hq1' : q < 1 := max_lt hq11 hq21
  let x : ℕ → K[X] × K[X] := fun n => (henselStep g a b)^[n] (μ₀, ν₀)
  have hx : ∀ n, HenselApproximation H g μ₀ ν₀ q n (x n) ∧ CoeffNormLe ((x (n + 1)).1 - (x n).1) (q ^ (n + 1)) ∧
      CoeffNormLe ((x (n + 1)).2 - (x n).2) (q ^ (n + 1)) := by
    have hstep' : ∀ n, HenselApproximation H g μ₀ ν₀ q n (x n) → HenselApproximation H g μ₀ ν₀ q (n + 1) (x (n + 1)) ∧
        CoeffNormLe ((x (n + 1)).1 - (x n).1) (q ^ (n + 1)) ∧
        CoeffNormLe ((x (n + 1)).2 - (x n).2) (q ^ (n + 1)) := by
      intro n h
      have e : x (n + 1) = henselStep g a b (x n) := Function.iterate_succ_apply' _ _ _
      rw [e]
      exact henselStep_spec hq0 hq1'.le hg hdeg hgH haH hbH hμ₀ hν₀ ha hb
        (coeffNormLe_mono hq2 (le_max_right _ _)) h
    have h0 : HenselApproximation H g μ₀ ν₀ q 0 (x 0) := by
      refine ⟨hμm, hνm, rfl, rfl, hμH, hνH, ?_, ?_, ?_⟩
      · simp only [x, Function.iterate_zero, id, sub_self]
        exact coeffNormLe_zero hq0
      · simp only [x, Function.iterate_zero, id, sub_self]
        exact coeffNormLe_zero hq0
      · simp only [x, Function.iterate_zero, id, zero_add, pow_one]
        exact coeffNormLe_mono hq1 (le_max_left _ _)
    have hall : ∀ n, HenselApproximation H g μ₀ ν₀ q n (x n) := by
      intro n
      induction n with
      | zero => exact h0
      | succ n ih => exact (hstep' n ih).1
    exact fun n => ⟨hall n, (hstep' n (hall n)).2⟩
  have hc1 : ∀ i, ∃ c, Tendsto (fun n => (x n).1.coeff i) atTop (𝓝 c) := fun i =>
    exists_tendsto_of_norm_sub_le_pow _ hq1' fun n => by rw [← coeff_sub]; exact (hx n).2.1 i
  have hc2 : ∀ i, ∃ c, Tendsto (fun n => (x n).2.coeff i) atTop (𝓝 c) := fun i =>
    exists_tendsto_of_norm_sub_le_pow _ hq1' fun n => by rw [← coeff_sub]; exact (hx n).2.2 i
  obtain ⟨μ, hμd, hμt⟩ := exists_polynomial_tendsto_coeff (fun n => (x n).1) μ₀.natDegree (fun n => ((hx n).1.d1).le) hc1
  obtain ⟨ν, hνd, hνt⟩ := exists_polynomial_tendsto_coeff (fun n => (x n).2) ν₀.natDegree (fun n => ((hx n).1.d2).le) hc2
  have hμ1 : μ.coeff μ₀.natDegree = 1 := by
    refine tendsto_nhds_unique (hμt _) ?_
    have : ∀ n, (x n).1.coeff μ₀.natDegree = 1 := fun n => by
      rw [← (hx n).1.d1]; exact (hx n).1.m1.coeff_natDegree
    simp only [this]
    exact tendsto_const_nhds
  have hν1 : ν.coeff ν₀.natDegree = 1 := by
    refine tendsto_nhds_unique (hνt _) ?_
    have : ∀ n, (x n).2.coeff ν₀.natDegree = 1 := fun n => by
      rw [← (hx n).1.d2]; exact (hx n).1.m2.coeff_natDegree
    simp only [this]
    exact tendsto_const_nhds
  have hμn : μ.natDegree = μ₀.natDegree :=
    le_antisymm hμd (le_natDegree_of_ne_zero (by rw [hμ1]; exact one_ne_zero))
  have hνn : ν.natDegree = ν₀.natDegree :=
    le_antisymm hνd (le_natDegree_of_ne_zero (by rw [hν1]; exact one_ne_zero))
  refine ⟨μ, ν, by rw [Monic, leadingCoeff, hμn, hμ1], by rw [Monic, leadingCoeff, hνn, hν1],
    hμn, hνn,
    fun i => hH.mem_of_tendsto (hμt i) (Eventually.of_forall fun n => (hx n).1.h1 i),
    fun i => hH.mem_of_tendsto (hνt i) (Eventually.of_forall fun n => (hx n).1.h2 i), ?_, ?_, ?_⟩
  · intro i
    rw [coeff_sub]
    refine lt_of_le_of_lt (le_of_tendsto ((hμt i).sub_const (μ₀.coeff i)).norm
      (Eventually.of_forall fun n => ?_)) hq1'
    rw [← coeff_sub]
    exact (hx n).1.s1 i
  · intro i
    rw [coeff_sub]
    refine lt_of_le_of_lt (le_of_tendsto ((hνt i).sub_const (ν₀.coeff i)).norm
      (Eventually.of_forall fun n => ?_)) hq1'
    rw [← coeff_sub]
    exact (hx n).1.s2 i
  · ext k
    refine tendsto_nhds_unique ?_ (tendsto_coeff_mul hμt hνt k)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1')
    rw [← norm_neg, neg_sub, ← coeff_sub]
    exact ((hx n).1.se k).trans (pow_le_pow_of_le_one hq0 hq1'.le (Nat.le_succ n))

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
