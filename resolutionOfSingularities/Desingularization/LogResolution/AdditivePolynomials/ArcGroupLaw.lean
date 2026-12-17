import Desingularization.LogResolution.AdditivePolynomials.ArcEmbedding
open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped NNReal

attribute [local instance] ValuedFieldEmbeddingSetting.nf ValuedFieldEmbeddingSetting.um ValuedFieldEmbeddingSetting.alg ValuedFieldEmbeddingSetting.chp

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {p : ℕ} [Fact p.Prime]
  {S : ValuedFieldEmbeddingSetting k K v p} [CompleteSpace S.P] {φ₀ : S.affinoidRing →+* PowerSeries S.P}
  (hφ : IsPowerSeriesLift S.K' S.N S.affinoidRing S.D φ₀)
include hφ

lemma arcGroupLawAt : ArcGroupLawAt S.η (arc φ₀ (lift_algebraMap_eq_C hφ)) ‖S.lam‖ := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_ambientSubfield S
  obtain ⟨t'', ht''⟩ := exists_isGaussPointOver_of_hasGaussPoints S.bigN (card_union_le_card_add_alephZero (card_singleton_le_card_add_alephZero (S.N : Set S.P) u))
  have ht2 : ‖u + t''‖ ≤ 1 := norm_add_le_of_le hu.1.le ht''.1.le
  obtain ⟨g, hg, hgx, s, hs, hsd, ρ, hρ1, hρ⟩ := exists_isometric_algEquiv_near_pointAt_add hφ S.ga S.aff S.le₂ S.univ (algebraMap_mem_affinoidRing S)
    (lift_algebraMap_eq_C hφ) S.lam_mem.2 (scalar_mem_affinoidRing S) (lift_scalar_eq_C hφ) hu ht''.1 ht2
  refine ⟨S.lam * u, S.lam * t'', g, ?_, hg, ?_, ?_⟩
  · refine ⟨by rw [norm_mul, hu.1, mul_one], by rw [norm_mul, ht''.1, mul_one], fun n a m l => ?_⟩
    exact norm_mul_pow_le_norm_double_sum hu ht'' (scalar_mem_ambientSubfield S) (fun m l => S.η (a m l))
      (fun m l => S.le₂ (S.hL _)) m l
  · intro h
    rw [arcPoint_arc, mul_div_cancel_left₀ _ S.lam_mem.2, ← pointAt_apply hφ hu.1.le, ← hgx, coe_codRestrictEmbedding]
  · refine ⟨ρ, hρ1, fun h => ?_⟩
    simp only []
    rw [arcPoint_arc, arcPoint_arc, ← mul_add, mul_div_cancel_left₀ _ S.lam_mem.2, ← pointAt_apply hφ ht2,
      ← hsd, ← pointAt_apply hφ hs, norm_pointAt_embedding hφ ht2]
    have := hρ (codRestrictEmbedding S h)
    rwa [coe_codRestrictEmbedding] at this

lemma exists_isStabilizedWithin (h : S.P ≃ₐ[k] S.P) (hiso : IsIsometryFixing (S.η.fieldRange : Set S.P) h) :
    ∃ c : ℝ, c < 1 ∧ IsStabilizedWithin S.η (arc φ₀ (lift_algebraMap_eq_C hφ)) ‖S.lam‖ h c := by
  have hh := hiso.1
  obtain ⟨t₁, ht₁⟩ := exists_isGaussPointOver_of_hasGaussPoints S.bigN (card_union_le_card_add_alephZero (card_image_le_card_add_alephZero (S.N : Set S.P) h))
  set s := h.symm (S.lam * t₁) / S.lam with hsdef
  have hs : ‖s‖ ≤ 1 := by
    rw [hsdef, norm_div, norm_symm_apply_eq h hh, norm_mul, ht₁.1, mul_one, div_self (norm_ne_zero_iff.2 S.lam_mem.2)]
  have hsd : h s = S.lam * t₁ / h S.lam := by rw [hsdef, map_div₀, AlgEquiv.apply_symm_apply]
  obtain ⟨x', hx'g, hx'e, hx'r⟩ := S.act h hiso s hs (pointAt hφ s hs) (isGoodPoint_pointAt hφ hs) (isFlowResidue_pointAt hφ hs)
  have hls : S.lam * s = h.symm (S.lam * t₁) := by
    rw [hsdef]; field_simp [S.lam_mem.2]
  have ht1eq : h (S.lam * s) / S.lam = t₁ := by
    rw [hls, AlgEquiv.apply_symm_apply, mul_div_cancel_left₀ _ S.lam_mem.2]
  rw [ht1eq] at hx'r
  obtain ⟨ρ, hρ1, hρ⟩ := exists_lt_one_norm_sub_le_of_isGoodPoint S.aff hx'g (isGoodPoint_pointAt hφ ht₁.1.le)
    (norm_sub_lt_one_of_isFlowResidue S.aff hx'r (isFlowResidue_pointAt hφ ht₁.1.le))
  refine ⟨ρ, hρ1, fun g m => ?_⟩
  have := norm_map_coeff_sub_mul_pow_le hφ h hh S.lam_mem.2 (scalar_mem_ambientSubfield S) ht₁ hs hsd x' hρ (codRestrictEmbedding S g) (hx'e g) m
  rw [arc_apply, coeff_arcRingHom]
  rwa [coe_codRestrictEmbedding] at this

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
