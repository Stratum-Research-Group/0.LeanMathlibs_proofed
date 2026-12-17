import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AlgebraicExtension
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

lemma sub_distinguished {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : graded A G) (c d : G) :
    ‖formalSeries G c - formalSeries G d‖ = ‖seminorm G c - seminorm G d‖ := by
  rw [← map_sub, ← map_sub]
  exact (hG _ (c - d).2).1

lemma norm_distinguished {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : graded A G) (c : G) :
    ‖formalSeries G c‖ = ‖seminorm G c‖ := (hG _ c.2).1

lemma completeSpace_of_maximal [CompleteSpace E₁] [CompleteSpace E₂] {A : Subfield E₁}
    (hA : IsClosed (A : Set E₁)) {G : Subring (E₁ × E₂)} (hG : Maximal (graded A) G) :
    IsComplete (Set.range (formalSeries G)) := by
  let S : Set (E₁ × E₂) := {z | ‖z.1‖ = ‖z.2‖} ∩ {z | z.1 ∈ A}
  have hS : IsClosed S := (isClosed_eq (continuous_norm.comp continuous_fst)
    (continuous_norm.comp continuous_snd)).inter (hA.preimage continuous_fst)
  have h1 : graded A G.topologicalClosure := by
    intro z hz
    have : z ∈ S := closure_minimal (fun w hw => hG.prop w hw) hS hz
    exact this
  have h2 := hG.le_of_ge h1 (Subring.le_topologicalClosure G)
  have hcl : IsClosed (G : Set (E₁ × E₂)) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    exact h2 hz
  haveI : CompleteSpace G := hcl.completeSpace_coe
  have hiso : Isometry (formalSeries G) := Isometry.of_dist_eq fun c d => by
    rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have := sub_distinguished hG.prop c d
    simp only [formalSeries, seminorm, RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype,
      RingHom.coe_fst, RingHom.coe_snd] at this ⊢
    rw [← this, max_self]
  exact hiso.isUniformInducing.isComplete_range

lemma norm_eval₂_eq {K : Type*} [CommRing K] (φ : K →+* E₁) (ψ : K →+* E₂)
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

lemma hull_eq_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (graded A) G) (b : E₁)
    (hbA : b ∈ A) (hb : b ≠ 0) (y : E₂) (hy : ‖y‖ = ‖b‖) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : G, ‖b‖ ^ n = ‖formalSeries G c‖ := by
  letI : Field G := (isField hG).toField
  by_contra hc
  push Not at hc
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hmem : (b, y) ∈ G := polynomial_of_maximal hG b y hbA fun p => by
    refine norm_eval₂_eq _ _ (norm_distinguished hG.prop) b y hy.symm p fun i hi j hj hij hh => ?_
    have hi' : p.coeff i ≠ 0 := mem_support_iff.1 hi
    have hj' : p.coeff j ≠ 0 := mem_support_iff.1 hj
    have hfi : ‖formalSeries G (p.coeff i)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact fun h0 => hi' (fst_injective hG.prop (by rw [h0, map_zero]))
    have hfj : ‖formalSeries G (p.coeff j)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact fun h0 => hj' (fst_injective hG.prop (by rw [h0, map_zero]))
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
  exact hc 1 one_pos ⟨_, hmem⟩ (by simp [formalSeries])

end Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension
