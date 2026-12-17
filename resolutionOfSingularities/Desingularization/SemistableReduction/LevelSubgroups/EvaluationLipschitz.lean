import Desingularization.SemistableReduction.LevelSubgroups.Displacement
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {ε : ℝ}

lemma norm_mul_sub_mul_le {x x' y y' : P} (hx' : ‖x'‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h1 : ‖x - x'‖ ≤ ε)
    (h2 : ‖y - y'‖ ≤ ε) : ‖x * y - x' * y'‖ ≤ ε := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_mul h1 hy (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (by simp)
  · exact (mul_le_mul hx' h2 (norm_nonneg _) zero_le_one).trans (by simp)

lemma norm_pow_sub_pow_le {x x' : P} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hε : 0 ≤ ε) (h : ‖x - x'‖ ≤ ε) :
    ∀ e : ℕ, ‖x ^ e - x' ^ e‖ ≤ ε
  | 0 => by simpa using hε
  | e + 1 => by
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx') hx
      (norm_pow_sub_pow_le hx hx' hε h e) h

lemma norm_evalMonomial_sub_le {z b : Fin j → P} (hε : 0 ≤ ε) (hz : ∀ m, ‖z m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    (hzb : ∀ m, ‖z m - b m‖ ≤ ε) (I : Fin j →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I‖ ≤ ε := by
  classical
  have hp : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I = ∏ m, a m ^ I m := fun a =>
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  rw [hp, hp]
  have hle : ∀ (a : Fin j → P), (∀ m, ‖a m‖ ≤ 1) → ∀ s : Finset (Fin j), ‖∏ m ∈ s, a m ^ I m‖ ≤ 1 :=
    fun a ha s => by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha m)
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simpa using hε
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact norm_mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb a)) (hle z hz s)
      (norm_pow_sub_pow_le (hz a) (hb a) hε (hzb a) _) ih

lemma norm_eval_sub_eval_le [CompleteSpace P] {z b : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (hε : 0 ≤ ε)
    (hzb : ∀ m, ‖z m - b m‖ ≤ ε) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - Desingularization.NonarchimedeanAnalysis.evalTsum b f‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hz hf).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hb hf)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  exact mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) (norm_evalMonomial_sub_le hε (fun m => (hz m).le) (fun m => (hb m).le) hzb I)
    (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
