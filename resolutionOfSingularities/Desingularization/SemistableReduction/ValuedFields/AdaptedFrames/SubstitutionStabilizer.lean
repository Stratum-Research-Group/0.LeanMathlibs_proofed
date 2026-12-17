import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.EtaElement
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
include hφ

lemma stabilizer_isSubgroup : GroupAt S.η (comparisonMap φ₀ (smul_scalar_eq_self hφ)) ‖S.lam‖ := by
  obtain ⟨u, hu⟩ := gaussNorm_kernel S
  obtain ⟨t'', ht''⟩ := gaussNormOver_of_large_index S.bigN (card_union_le (card_singleton_le (S.N : Set S.P) u))
  have ht2 : ‖u + t''‖ ≤ 1 := norm_add_le_max hu.1.le ht''.1.le
  obtain ⟨g, hg, hgx, s, hs, hsd, ρ, hρ1, hρ⟩ := group_closed hφ S.ga S.aff S.le₂ S.univ (scalar_mem_completion S)
    (smul_scalar_eq_self hφ) S.lam_mem.2 (lambda_mem_completion S) (smul_lambda_eq_self hφ) hu ht''.1 ht2
  refine ⟨S.lam * u, S.lam * t'', g, ?_, hg, ?_, ?_⟩
  · refine ⟨by rw [norm_mul, hu.1, mul_one], by rw [norm_mul, ht''.1, mul_one], fun n a m l => ?_⟩
    exact gaussNorm_mul_pair hu ht'' (lambda_mem_kernel S) (fun m l => S.η (a m l))
      (fun m l => S.le₂ (S.hL _)) m l
  · intro h
    rw [arcPoint_map, mul_div_cancel_left₀ _ S.lam_mem.2, ← extension_apply hφ hu.1.le, ← hgx, coe_eta]
  · refine ⟨ρ, hρ1, fun h => ?_⟩
    simp only []
    rw [arcPoint_map, arcPoint_map, ← mul_add, mul_div_cancel_left₀ _ S.lam_mem.2, ← extension_apply hφ ht2,
      ← hsd, ← extension_apply hφ hs, norm_substitution_eta hφ ht2]
    have := hρ (canonicalElement S h)
    rwa [coe_eta] at this

lemma mem_stabilizer (h : S.P ≃ₐ[k] S.P) (hiso : IsIsoOver (S.η.fieldRange : Set S.P) h) :
    ∃ c : ℝ, c < 1 ∧ IsStabilizedBy S.η (comparisonMap φ₀ (smul_scalar_eq_self hφ)) ‖S.lam‖ h c := by
  have hh := hiso.1
  obtain ⟨t₁, ht₁⟩ := gaussNormOver_of_large_index S.bigN (card_union_le (card_image_le (S.N : Set S.P) h))
  set s := h.symm (S.lam * t₁) / S.lam with hsdef
  have hs : ‖s‖ ≤ 1 := by
    rw [hsdef, norm_div, isometry_symm h hh, norm_mul, ht₁.1, mul_one, div_self (norm_ne_zero_iff.2 S.lam_mem.2)]
  have hsd : h s = S.lam * t₁ / h S.lam := by rw [hsdef, map_div₀, AlgEquiv.apply_symm_apply]
  obtain ⟨x', hx'g, hx'e, hx'r⟩ := S.act h hiso s hs (generatorX hφ s hs) (extension_good hφ hs) (residueAt_extension hφ hs)
  have hls : S.lam * s = h.symm (S.lam * t₁) := by
    rw [hsdef]; field_simp [S.lam_mem.2]
  have ht1eq : h (S.lam * s) / S.lam = t₁ := by
    rw [hls, AlgEquiv.apply_symm_apply, mul_div_cancel_left₀ _ S.lam_mem.2]
  rw [ht1eq] at hx'r
  obtain ⟨ρ, hρ1, hρ⟩ := good_two S.aff hx'g (extension_good hφ ht₁.1.le)
    (residueAt_eq_of_near S.aff hx'r (residueAt_extension hφ ht₁.1.le))
  refine ⟨ρ, hρ1, fun g m => ?_⟩
  have := coeff_stabilizes hφ h hh S.lam_mem.2 (lambda_mem_kernel S) ht₁ hs hsd x' hρ (canonicalElement S g) (hx'e g) m
  rw [map_apply, coeff_mapRing]
  rwa [coe_eta] at this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
