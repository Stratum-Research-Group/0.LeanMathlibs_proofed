import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CompletionComparison
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

open scoped NNReal

attribute [local instance] ReductionSetup.nf ReductionSetup.um ReductionSetup.alg ReductionSetup.chp

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {p : ℕ} [Fact p.Prime]
  {S : ReductionSetup k K v p} [CompleteSpace S.P] {φ₀ : S.comparisonConstant →+* PowerSeries S.P}
  (hφ : IsLift S.K' S.N S.comparisonConstant S.D φ₀)

omit [CompleteSpace S.P] in
lemma eta_ne_zero (g : K) (hg : g ≠ 0) : S.η g ≠ 0 := (map_ne_zero S.η).2 hg

variable (S) in
lemma gaussNorm_kernel : ∃ u, gaussNormOver k (S.N : Set S.P) u := gaussNormOver_of_large_index S.bigN (card_self_le _)

include hφ

lemma smul_scalar_eq_self (c : k) : φ₀ ⟨_, scalar_mem_completion S c⟩ = PowerSeries.C (algebraMap k S.P c) := by
  obtain ⟨u, hu⟩ := gaussNorm_kernel S
  exact phi_invariant hφ S.le₂ (baseField_le_completion S) hu S.scal.1 S.le₁ _ (S.P₀_k c)

lemma smul_lambda_eq_self : φ₀ ⟨_, lambda_mem_completion S⟩ = PowerSeries.C S.lam := by
  obtain ⟨u, hu⟩ := gaussNorm_kernel S
  exact phi_invariant hφ S.le₂ (baseField_le_completion S) hu S.scal.1 S.le₁ _ S.lam_mem.1

lemma eta_mem_integers (g : K) (hg : g ≠ 0) (m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (φ₀ (canonicalElement S g))‖ < ‖S.η g‖ := by
  obtain ⟨u, hu⟩ := gaussNorm_kernel S
  obtain ⟨e, c, hc, h⟩ := S.const g hg
  exact coeff_lt_of_isConst hφ S.le₂ (baseField_le_completion S) hu (y := canonicalElement S g) (eta_ne_zero g hg) e c hc h m hm

lemma norm_substitution_eta {t : S.P} (ht : ‖t‖ ≤ 1) (g : K) : ‖generatorX hφ t ht (canonicalElement S g)‖ = ‖S.η g‖ := by
  by_cases hg : g = 0
  · subst hg; simp
  · obtain ⟨u, hu⟩ := gaussNorm_kernel S
    have h := extension_sub_lt hφ S.le₂ hu (y := canonicalElement S g) (eta_ne_zero g hg) (fun m hm => eta_mem_integers hφ g hg m hm) ht
    rw [coe_eta] at h
    have e : generatorX hφ t ht (canonicalElement S g) = S.η g + (generatorX hφ t ht (canonicalElement S g) - S.η g) := by ring
    rw [e]
    exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h) |>.trans (max_eq_left h.le)

lemma isArc : IsArc S.η (comparisonMap φ₀ (smul_scalar_eq_self hφ)) ‖S.lam‖ where
  pos := norm_pos_iff.2 S.lam_mem.2
  const g := by rw [map_apply, coeff_mapRing, pow_zero, one_mul, (hφ.1 _).2, coe_eta]
  conv g := by
    simp_rw [norm_coeff_map]; exact restrict_of_lift hφ _
  coeff_mul_pow_degree_lt g hg m hm := by rw [norm_coeff_map]; exact eta_mem_integers hφ g hg m hm

lemma ne_zero : IsNonzero S.η (comparisonMap φ₀ (smul_scalar_eq_self hφ)) ‖S.lam‖ := by
  obtain ⟨u, hu⟩ := gaussNorm_kernel S
  refine ⟨S.lam * u, by rw [norm_mul, hu.1, mul_one], fun ⟨c, hc1, hc⟩ => ?_⟩
  refine exists_coeff_ne_zero hφ S.le₂ S.η S.nn S.ga hu S.hL ⟨c, hc1, fun g => ?_⟩
  have := hc g
  rwa [arcPoint_map, mul_div_cancel_left₀ _ S.lam_mem.2] at this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
