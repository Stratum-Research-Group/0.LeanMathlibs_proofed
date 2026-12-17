import Desingularization.LogResolution.OrthonormalFrames.PBasisSumDensity
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma exists_pBasisSum_eq_toCompletion {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (F : boundedSubring σ N) :
    ∃ a, pBasisSum σ N p u a = toCompletion σ N F := by
  obtain ⟨f, hf, hF⟩ := exists_eq_pBasisExpansion hu (F : MvPowerSeries σ N) (hasBoundedCoeffs_coe F)
  let aO : (τ ⊕ σ → Fin p) → boundedSubring σ N := fun I =>
    ⟨f (fun i => I (Sum.inl i)) (fun m => I (Sum.inr m)), mem_boundedSubring.2 (hf _ _)⟩
  refine ⟨fun I => toCompletion σ N (aO I), ?_⟩
  rw [pBasisSum_toCompletion]
  congr 1
  apply Subtype.ext
  exact hF.symm

lemma exists_norm_sub_pBasisSum_lt {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x : completion σ N) (e : ℝ) (he : 0 < e) :
    ∃ a, ‖x - pBasisSum σ N p u a‖ < e := by
  obtain ⟨f, g, hfg⟩ := exists_norm_sub_toCompletion_div_lt x e he
  by_cases hg : toCompletion σ N g = 0
  · refine ⟨0, ?_⟩
    rw [pBasisSum_zero]
    rw [hg, div_zero] at hfg
    exact hfg
  · obtain ⟨a, ha⟩ := exists_pBasisSum_eq_toCompletion (σ := σ) hu (f * g ^ (p - 1))
    refine ⟨fun I => a I * (toCompletion σ N g)⁻¹, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
    have hz : toCompletion σ N g ^ q * ((toCompletion σ N g)⁻¹) ^ (q + 1) = (toCompletion σ N g)⁻¹ := by
      rw [inv_pow, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero q hg), one_mul]
    have key : toCompletion σ N (f * g ^ (p - 1)) * ((toCompletion σ N g)⁻¹) ^ p = toCompletion σ N f / toCompletion σ N g := by
      rw [map_mul, map_pow, hq, Nat.add_sub_cancel, mul_assoc, hz, div_eq_mul_inv]
    rw [pBasisSum_mul_right, ha, key]
    exact hfg

lemma exists_eq_pBasisSum {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x : completion σ N) : ∃ a, x = pBasisSum σ N p u a := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hr : ∀ n : ℕ, 0 < ((1 / 2 : ℝ) ^ n) ^ p := fun n => by positivity
  choose a ha using fun n : ℕ => exists_norm_sub_pBasisSum_lt (σ := σ) hu x _ (hr n)
  have hstep : ∀ n I, dist (a n I) (a (n + 1) I) ≤ 2 / 2 / 2 ^ n := by
    intro n I
    rw [dist_eq_norm]
    have h1 := norm_pow_le_norm_pBasisSum hu (a n - a (n + 1)) I
    rw [pBasisSum_sub, Pi.sub_apply] at h1
    have h2 : ‖pBasisSum σ N p u (a n) - pBasisSum σ N p u (a (n + 1))‖ < ((1 / 2 : ℝ) ^ n) ^ p := by
      have e : pBasisSum σ N p u (a n) - pBasisSum σ N p u (a (n + 1)) =
          (x - pBasisSum σ N p u (a (n + 1))) - (x - pBasisSum σ N p u (a n)) := by ring
      rw [e]
      have hm := IsUltrametricDist.norm_add_le_max (x - pBasisSum σ N p u (a (n + 1)))
        (-(x - pBasisSum σ N p u (a n)))
      rw [norm_neg, ← sub_eq_add_neg] at hm
      refine lt_of_le_of_lt hm (max_lt ?_ (ha n))
      refine lt_of_lt_of_le (ha (n + 1)) ?_
      apply pow_le_pow_left₀ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    have h3 : ‖a n I - a (n + 1) I‖ < (1 / 2 : ℝ) ^ n :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) hp0).1 (h1.trans_lt h2)
    have : (2 : ℝ) / 2 / 2 ^ n = (1 / 2) ^ n := by rw [one_div_pow]; ring
    rw [this]
    exact h3.le
  choose b hb using fun I => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (fun n => hstep n I))
  have hab : Tendsto a atTop (𝓝 b) := tendsto_pi_nhds.2 hb
  have h1 : Tendsto (fun n => pBasisSum σ N p u (a n)) atTop (𝓝 (pBasisSum σ N p u b)) :=
    ((continuous_pBasisSum u).tendsto b).comp hab
  have h2 : Tendsto (fun n => pBasisSum σ N p u (a n)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ p) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).pow p
      rwa [zero_pow hp0] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [norm_sub_rev]
    exact (ha n).le
  exact ⟨b, tendsto_nhds_unique h2 h1⟩

end
end Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
