import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralEvalNorm
open Polynomial

namespace Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

lemma norm_graphFst_sub_eq {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) (c d : G) :
    ‖graphFst G c - graphFst G d‖ = ‖graphSnd G c - graphSnd G d‖ := by
  rw [← map_sub, ← map_sub]; exact (hG _ (c - d).2).1

lemma norm_graphFst_eq {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) (c : G) :
    ‖graphFst G c‖ = ‖graphSnd G c‖ := (hG _ c.2).1

lemma isComplete_range_graphFst_of_maximal [CompleteSpace E₁] [CompleteSpace E₂] {A : Subfield E₁}
    (hA : IsClosed (A : Set E₁)) {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) :
    IsComplete (Set.range (graphFst G)) := by
  let S : Set (E₁ × E₂) := {z | ‖z.1‖ = ‖z.2‖} ∩ {z | z.1 ∈ A}
  have hS : IsClosed S := (isClosed_eq (continuous_norm.comp continuous_fst)
    (continuous_norm.comp continuous_snd)).inter (hA.preimage continuous_fst)
  have h1 : IsIsometricGraph A G.topologicalClosure := by
    intro z hz
    have : z ∈ S := closure_minimal (fun w hw => hG.prop w hw) hS hz
    exact this
  have h2 := hG.le_of_ge h1 (Subring.le_topologicalClosure G)
  have hcl : IsClosed (G : Set (E₁ × E₂)) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    exact h2 hz
  haveI : CompleteSpace G := hcl.completeSpace_coe
  have hiso : Isometry (graphFst G) := Isometry.of_dist_eq fun c d => by
    rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have := norm_graphFst_sub_eq hG.prop c d
    simp only [graphFst, graphSnd, RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype,
      RingHom.coe_fst, RingHom.coe_snd] at this ⊢
    rw [← this, max_self]
  exact hiso.isUniformInducing.isComplete_range

lemma norm_eval₂_eq_of_norms_distinct {K : Type*} [CommRing K] (φ : K →+* E₁) (ψ : K →+* E₂)
    (h : ∀ c, ‖φ c‖ = ‖ψ c‖) (b : E₁) (y : E₂) (hby : ‖b‖ = ‖y‖) (p : K[X])
    (hd : ∀ i ∈ p.support, ∀ j ∈ p.support, i ≠ j →
      ‖φ (p.coeff i) * b ^ i‖ ≠ ‖φ (p.coeff j) * b ^ j‖) :
    ‖p.eval₂ φ b‖ = ‖p.eval₂ ψ y‖ := by
  have e : ∀ i, ‖φ (p.coeff i) * b ^ i‖₊ = ‖ψ (p.coeff i) * y ^ i‖₊ := fun i => by
    rw [← NNReal.coe_inj]; simp [h, hby]
  rw [eval₂_eq_sum, eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, ← coe_nnnorm,
    ← coe_nnnorm, IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne,
    IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne]
  · simp only [e]
  · intro i hi j hj hij
    rw [← e, ← e]
    intro hh
    exact hd i hi j hj hij (by rw [← coe_nnnorm, hh, coe_nnnorm])
  · intro i hi j hj hij hh
    exact hd i hi j hj hij (by rw [← coe_nnnorm, hh, coe_nnnorm])

lemma exists_pow_norm_eq_norm_graphFst_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) (b : E₁)
    (hbA : b ∈ A) (hb : b ≠ 0) (y : E₂) (hy : ‖y‖ = ‖b‖) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : G, ‖b‖ ^ n = ‖graphFst G c‖ := by
  letI : Field G := (isField_of_maximal hG).toField
  by_contra hc
  push Not at hc
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hmem : (b, y) ∈ G := mem_of_maximal_of_norm_eval₂_eq hG b y hbA fun p => by
    refine norm_eval₂_eq_of_norms_distinct _ _ (norm_graphFst_eq hG.prop) b y hy.symm p fun i hi j hj hij hh => ?_
    have hi' : p.coeff i ≠ 0 := mem_support_iff.1 hi
    have hj' : p.coeff j ≠ 0 := mem_support_iff.1 hj
    have hfi : ‖graphFst G (p.coeff i)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact fun h0 => hi' (graphFst_injective hG.prop (by rw [h0, map_zero]))
    have hfj : ‖graphFst G (p.coeff j)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact fun h0 => hj' (graphFst_injective hG.prop (by rw [h0, map_zero]))
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at hh
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · apply hc (j - i) (by omega) (p.coeff i / p.coeff j)
      rw [map_div₀, norm_div, eq_div_iff hfj]
      apply mul_right_cancel₀ (pow_ne_zero i hb0.ne')
      rw [hh, mul_right_comm, pow_sub_mul_pow _ hlt.le, mul_comm]
    · apply hc (i - j) (by omega) (p.coeff j / p.coeff i)
      rw [map_div₀, norm_div, eq_div_iff hfi]
      apply mul_right_cancel₀ (pow_ne_zero j hb0.ne')
      rw [← hh, mul_right_comm, pow_sub_mul_pow _ hlt.le, mul_comm]
  exact hc 1 one_pos ⟨_, hmem⟩ (by simp [graphFst])

end Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs
