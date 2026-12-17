import Desingularization.LogResolution.AdditivePolynomials.IntegralRingHomExtension
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_pow_mul_lt {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, θ ^ N * A < δ := by
  have ht : Filter.Tendsto (fun n : ℕ => θ ^ n * A) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ).mul_const A
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  exact ⟨N, hN N le_rfl⟩

lemma tendsToZeroCofinite_of_le_geometric {t : ℕ → P} {θ A : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hA : 0 ≤ A)
    (h : ∀ n, ‖t n‖ ≤ θ ^ n * A) : TendsToZeroCofinite t := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_pow_mul_lt hθ0 hθ A hδ
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  by_contra hc
  push Not at hc
  have : θ ^ n * A ≤ θ ^ N * A :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ.le hc) hA
  linarith [h n]

lemma isRestricted_coe {σ : Type} (q : MvPolynomial σ P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (q : MvPowerSeries σ P) := by
  intro δ hδ
  refine q.support.finite_toSet.subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
  have : q.coeff I ≠ 0 := fun h0 => by rw [h0, norm_zero] at hI; linarith
  exact MvPolynomial.mem_support_iff.2 this

lemma norm_evalTsum_le {σ : Type} {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1) {f : MvPowerSeries σ P}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ I, ‖coeff I f‖ ≤ B) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ ≤ B := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB fun I => ?_
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha I
  rw [one_pow] at this
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (h I)

lemma evalTsum_coe {r : ℕ} (a : Fin r → P) (q : MvPolynomial (Fin r) P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (q : MvPowerSeries (Fin r) P) = MvPolynomial.eval a q := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_sum (s := q.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe]; rfl

theorem exists_isRestricted_sum_evalTsum_of_approx [CompleteSpace P] {r s : ℕ} (E : Subfield P) (hE : IsClosed (E : Set P))
    (a : Fin r → P) (ha : ∀ ν, ‖a ν‖ ≤ 1) (w : Fin s → P) (hw : ∀ J, ‖w J‖ ≤ 1) (V : Set P)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hstep : ∀ y ∈ V, ∃ z : Fin s → MvPolynomial (Fin r) P,
      (∀ J α, (z J).coeff α ∈ E ∧ ‖(z J).coeff α‖ ≤ ‖y‖) ∧
      y - ∑ J, MvPolynomial.eval a (z J) * w J ∈ V ∧
      ‖y - ∑ J, MvPolynomial.eval a (z J) * w J‖ ≤ θ * ‖y‖) :
    ∀ y ∈ V, ∃ Z : Fin s → MvPowerSeries (Fin r) P, (∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted (Z J)) ∧
      (∀ J I, coeff I (Z J) ∈ E ∧ ‖coeff I (Z J)‖ ≤ ‖y‖) ∧ y = ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a (Z J) * w J := by
  classical
  intro y hy
  choose z hzc hzV hzn using hstep
  let Φ : (Fin s → MvPolynomial (Fin r) P) → P := fun q => ∑ J, MvPolynomial.eval a (q J) * w J
  let nxt : V → V := fun v => ⟨(v : P) - Φ (z (v : P) v.2), hzV (v : P) v.2⟩
  let seq : ℕ → V := fun n => nxt^[n] ⟨y, hy⟩
  have hs0 : seq 0 = ⟨y, hy⟩ := rfl
  have hsS : ∀ n, ((seq (n+1) : V) : P) = ((seq n : V) : P) - Φ (z ((seq n : V) : P) (seq n).2) := by
    intro n
    simp only [seq, Function.iterate_succ_apply']
    rfl
  set zn : ℕ → Fin s → MvPolynomial (Fin r) P := fun n => z (seq n) (seq n).2 with hzn_def
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hnorm : ∀ n, ‖(seq n : P)‖ ≤ θ ^ n * ‖y‖ := by
    intro n; induction n with
    | zero => simp [hs0]
    | succ n ih =>
      rw [hsS]
      calc _ ≤ θ * ‖(seq n : P)‖ := hzn _ _
        _ ≤ θ * (θ ^ n * ‖y‖) := mul_le_mul_of_nonneg_left ih hθ0
        _ = θ ^ (n+1) * ‖y‖ := by ring
  have hcz : ∀ n J α, (zn n J).coeff α ∈ E ∧ ‖(zn n J).coeff α‖ ≤ θ ^ n * ‖y‖ := fun n J α =>
    ⟨(hzc _ _ J α).1, (hzc _ _ J α).2.trans (hnorm n)⟩
  have htel : ∀ N, y - ∑ n ∈ Finset.range N, Φ (zn n) = seq N := by
    intro N; induction N with
    | zero => simp [hs0]
    | succ N ih => rw [Finset.sum_range_succ, hsS, sub_add_eq_sub_sub, ih]
  let Z : Fin s → MvPowerSeries (Fin r) P := fun J I => ∑' n, (zn n J).coeff I
  have hZc : ∀ J I, coeff I (Z J) = ∑' n, (zn n J).coeff I := fun J I => rfl
  have htail : ∀ J I N, ‖coeff I (Z J) - ∑ n ∈ Finset.range N, (zn n J).coeff I‖ ≤ θ ^ N * ‖y‖ := by
    intro J I N
    rw [hZc]
    refine norm_tsum_sub_sum_le (summable_of_tendsToZeroCofinite (tendsToZeroCofinite_of_le_geometric hθ0 hθ hy0 fun n => (hcz n J I).2)) _
      (by positivity) fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    exact (hcz n J I).2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ.le hn) hy0)
  have hZr : ∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted (Z J) := by
    intro J δ hδ
    obtain ⟨N, hN⟩ := exists_pow_mul_lt hθ0 hθ ‖y‖ hδ
    refine ((Finset.range N).biUnion fun n => (zn n J).support).finite_toSet.subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI
    by_contra hc
    have h0 : ∑ n ∈ Finset.range N, (zn n J).coeff I = 0 := Finset.sum_eq_zero fun n hn => by
      by_contra h1
      exact hc (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨n, hn, MvPolynomial.mem_support_iff.2 h1⟩))
    have := htail J I N
    rw [h0, sub_zero] at this
    linarith
  refine ⟨Z, hZr, fun J I => ⟨?_, ?_⟩, ?_⟩
  · rw [hZc]; exact tsum_mem_subfield_of_isClosed hE fun n => (hcz n J I).1
  · rw [hZc]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hy0 fun n => (hcz n J I).2.trans
      (mul_le_of_le_one_left hy0 (pow_le_one₀ hθ0 hθ.le))
  · have key : ∀ N, ‖y - ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a (Z J) * w J‖ ≤ θ ^ N * ‖y‖ := by
      intro N
      set pN : Fin s → MvPolynomial (Fin r) P := fun J => ∑ n ∈ Finset.range N, zn n J with hpN
      have hΦ : ∑ n ∈ Finset.range N, Φ (zn n) =
          ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a (pN J : MvPowerSeries (Fin r) P) * w J := by
        simp only [Φ, pN, evalTsum_coe, map_sum, Finset.sum_mul]
        exact Finset.sum_comm
      have h1 : y - ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a (Z J) * w J =
          seq N - ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a (Z J - (pN J : MvPowerSeries (Fin r) P)) * w J := by
        rw [← htel N, hΦ]
        simp only [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub ha (hZr _) (isRestricted_coe _), sub_mul, Finset.sum_sub_distrib]
        ring
      rw [h1]
      have hb : 0 ≤ θ ^ N * ‖y‖ := by positivity
      refine (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_sub_le_max _ _).trans (max_le (hnorm N) ?_)
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun J _ => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hw J)).trans ?_
      refine norm_evalTsum_le ha hb fun I => ?_
      rw [map_sub, MvPolynomial.coeff_coe, hpN, MvPolynomial.coeff_sum]
      exact htail J I N
    have ht : Filter.Tendsto (fun n : ℕ => θ ^ n * ‖y‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ).mul_const ‖y‖
    have h0 := ge_of_tendsto' ht key
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
