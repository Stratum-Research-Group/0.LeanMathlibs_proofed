import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdmissiblePointLimits
open MvPolynomial Filter Topology
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace TateHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem tendsto_cofinite_zero_of_norm_sub_coeff_le_pow (π : A →+* F) (c : (Fin e →₀ ℕ) → F) (P : ℕ → MvPolynomial (Fin e) A) (θ : ℝ)
    (hθ1 : θ < 1) (hb : ∀ n d, ‖c d - π (coeff d (P n))‖ ≤ θ ^ (n + 1)) (h0 : 0 ≤ θ) :
    Tendsto c cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hθ1
  refine Filter.eventually_cofinite.2 ((P n).support.finite_toSet.subset fun d hd => ?_)
  by_contra hns
  apply hd
  have h1 := hb n d
  rw [notMem_support_iff.1 hns, map_zero, sub_zero] at h1
  rw [dist_zero_right]
  exact lt_of_le_of_lt (h1.trans (pow_le_pow_of_le_one h0 hθ1.le (Nat.le_succ n))) hn

theorem hasSum_coeff_mul_prod_pow_eval₂Hom (π : A →+* F) (σ : Fin e → F) (P : MvPolynomial (Fin e) A) :
    HasSum (fun d => π (coeff d P) * ∏ i, σ i ^ d i) (eval₂Hom π σ P) := by
  rw [coe_eval₂Hom, eval₂_eq']
  exact hasSum_sum_of_ne_finset_zero fun d hd => by rw [notMem_support_iff.1 hd, map_zero, zero_mul]

theorem norm_prod_pow_le_one (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) (d : Fin e →₀ ℕ) : ‖∏ i, σ i ^ d i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hσ i))

theorem hasSum_mul_prod_pow_of_tendsto_eval₂Hom [CompleteSpace F] (π : A →+* F) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (c : (Fin e →₀ ℕ) → F) (P : ℕ → MvPolynomial (Fin e) A) (θ : ℝ) (h0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hb : ∀ n d, ‖c d - π (coeff d (P n))‖ ≤ θ ^ (n + 1)) (L : F)
    (hL : Tendsto (fun n => eval₂Hom π σ (P n)) atTop (𝓝 L)) :
    HasSum (fun d => c d * ∏ i, σ i ^ d i) L := by
  have hc := tendsto_cofinite_zero_of_norm_sub_coeff_le_pow π c P θ hθ1 hb h0
  have hsum : Summable fun d => c d * ∏ i, σ i ^ d i := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero] at hc ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) hc
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one σ hσ d)
  have hT : Tendsto (fun n => eval₂Hom π σ (P n)) atTop (𝓝 (∑' d, c d * ∏ i, σ i ^ d i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hθ1).comp (tendsto_add_atTop_nat 1))
    have hf := hasSum_coeff_mul_prod_pow_eval₂Hom π σ (P n)
    rw [norm_sub_rev, ← hf.tsum_eq, ← hsum.tsum_sub hf.summable]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg h0 _) (fun d => ?_)
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one σ hσ d)).trans (hb n d)
  rw [tendsto_nhds_unique hL hT]
  exact hsum.hasSum

end TateHensel
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
