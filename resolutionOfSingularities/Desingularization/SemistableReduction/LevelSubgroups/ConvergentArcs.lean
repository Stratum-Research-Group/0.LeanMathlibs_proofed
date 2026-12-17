import Desingularization.SemistableReduction.LevelSubgroups.ArcHomomorphisms
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped NNReal

attribute [local instance] ValuedCurveSetting.nf ValuedCurveSetting.um ValuedCurveSetting.alg ValuedCurveSetting.chp

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {p : ℕ} [Fact p.Prime]
  {S : ValuedCurveSetting k K v p} [CompleteSpace S.P] {φ₀ : S.coordRing →+* PowerSeries S.P}
  (hφ : IsRestrictedSeriesLift S.K' S.N S.coordRing S.D φ₀)

omit [CompleteSpace S.P] in
lemma embedding_ne_zero (g : K) (hg : g ≠ 0) : S.η g ≠ 0 := (map_ne_zero S.η).2 hg

variable (S) in
lemma exists_isGaussPointOver_universalField : ∃ u, IsGaussPointOver k (S.N : Set S.P) u :=
  exists_isGaussPointOver_of_hasGaussPoints S.bigN (mk_le_mk_add_alephZero _)

include hφ

lemma lift_algebraMap_eq_C (c : k) : φ₀ ⟨_, algebraMap_mem_coordRing S c⟩ = PowerSeries.C (algebraMap k S.P c) := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_universalField S
  exact eq_C_of_mem_of_forall_exists_pow_eq hφ S.le₂ (constantField_le_coordRing S) hu S.scal.1 S.le₁ _ (S.P₀_k c)

lemma lift_scalar_eq_C : φ₀ ⟨_, scalar_mem_coordRing S⟩ = PowerSeries.C S.lam := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_universalField S
  exact eq_C_of_mem_of_forall_exists_pow_eq hφ S.le₂ (constantField_le_coordRing S) hu S.scal.1 S.le₁ _ S.lam_mem.1

lemma norm_coeff_lift_embedding_lt (g : K) (hg : g ≠ 0) (m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (φ₀ (codRestrictEmbedding S g))‖ < ‖S.η g‖ := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_universalField S
  obtain ⟨e, c, hc, h⟩ := S.const g hg
  exact norm_coeff_lt_of_norm_pow_sub_lt hφ S.le₂ (constantField_le_coordRing S) hu (y := codRestrictEmbedding S g) (embedding_ne_zero g hg) e c hc h m hm

lemma norm_pointOfLift_codRestrictEmbedding {t : S.P} (ht : ‖t‖ ≤ 1) (g : K) : ‖pointOfLift hφ t ht (codRestrictEmbedding S g)‖ = ‖S.η g‖ := by
  by_cases hg : g = 0
  · subst hg; simp
  · obtain ⟨u, hu⟩ := exists_isGaussPointOver_universalField S
    have h := norm_pointOfLift_sub_lt hφ S.le₂ hu (y := codRestrictEmbedding S g) (embedding_ne_zero g hg)
      (fun m hm => norm_coeff_lift_embedding_lt hφ g hg m hm) ht
    rw [coe_codRestrictEmbedding] at h
    have e : pointOfLift hφ t ht (codRestrictEmbedding S g) = S.η g + (pointOfLift hφ t ht (codRestrictEmbedding S g) - S.η g) := by ring
    rw [e]
    exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h) |>.trans
      (max_eq_left h.le)

lemma isConvergentArc_arcAlgHom : IsConvergentArc S.η (arcAlgHom φ₀ (lift_algebraMap_eq_C hφ)) ‖S.lam‖ where
  pos := norm_pos_iff.2 S.lam_mem.2
  const g := by rw [arcAlgHom_apply, coeff_arcRingHom, pow_zero, one_mul, (hφ.1 _).2, coe_codRestrictEmbedding]
  conv g := by
    simp_rw [norm_coeff_arcAlgHom_mul_pow]; exact isRestricted_of_isRestrictedSeriesLift hφ _
  coeff_mul_pow_degree_lt g hg m hm := by rw [norm_coeff_arcAlgHom_mul_pow]; exact norm_coeff_lift_embedding_lt hφ g hg m hm

lemma isNonNullArc_arcAlgHom : IsNonNullArc S.η (arcAlgHom φ₀ (lift_algebraMap_eq_C hφ)) ‖S.lam‖ := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_universalField S
  refine ⟨S.lam * u, by rw [norm_mul, hu.1, mul_one], fun ⟨c, hc1, hc⟩ => ?_⟩
  refine not_exists_pointOfLift_close_of_nullArcs hφ S.le₂ S.η S.nn S.ga hu S.hL ⟨c, hc1, fun g => ?_⟩
  have := hc g
  rwa [arcPoint_arcAlgHom, mul_div_cancel_left₀ _ S.lam_mem.2] at this

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
