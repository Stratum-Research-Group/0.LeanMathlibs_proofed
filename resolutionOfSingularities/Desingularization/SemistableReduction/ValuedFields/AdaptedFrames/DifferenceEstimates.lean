import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DisplacementDerivation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {ε : ℝ}

lemma mul_sub_mul_le {x x' y y' : P} (hx' : ‖x'‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h1 : ‖x - x'‖ ≤ ε)
    (h2 : ‖y - y'‖ ≤ ε) : ‖x * y - x' * y'‖ ≤ ε := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_mul h1 hy (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (by simp)
  · exact (mul_le_mul hx' h2 (norm_nonneg _) zero_le_one).trans (by simp)

lemma pow_sub_pow_le {x x' : P} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hε : 0 ≤ ε) (h : ‖x - x'‖ ≤ ε) :
    ∀ e : ℕ, ‖x ^ e - x' ^ e‖ ≤ ε
  | 0 => by simpa using hε
  | e + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx') hx
      (pow_sub_pow_le hx hx' hε h e) h

lemma monomial_sub_le {z b : Fin j → P} (hε : 0 ≤ ε) (hz : ∀ m, ‖z m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    (hzb : ∀ m, ‖z m - b m‖ ≤ ε) (I : Fin j →₀ ℕ) : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial z I - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I‖ ≤ ε := by
  classical
  have hp : ∀ a : Fin j → P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I = ∏ m, a m ^ I m := fun a =>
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
    exact mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb a)) (hle z hz s)
      (pow_sub_pow_le (hz a) (hb a) hε (hzb a) _) ih

lemma evalAt_sub_evalAt [CompleteSpace P] {z b : Fin j → P} (hz : IsInDomain z) (hb : IsInDomain b) (hε : 0 ≤ ε)
    (hzb : ∀ m, ‖z m - b m‖ ≤ ε) {f : series j P} (hf : IsBounded f) :
    ‖evalAt z f - evalAt b f‖ ≤ ε * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  rw [eval_eq_tsum, eval_eq_tsum, ← (summable_eval hz hf).tsum_sub (summable_eval hb hf)]
  refine norm_tsum_le_of_le (mul_nonneg hε (supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  exact mul_le_mul (norm_coeff_le_supNorm hf I) (monomial_sub_le hε (fun m => (hz m).le) (fun m => (hb m).le) hzb I)
    (norm_nonneg _) (supNorm_nonneg f)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
