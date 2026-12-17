import Desingularization.HahnEmbedding.NewtonSequence
open Set MvPolynomial

namespace Desingularization.AbsorbingWords.GenericFamilyEvaluation

variable {k K E : Type*} [Field k] [Field K] [Algebra k K] [NormedField E] [IsUltrametricDist E]
  [Algebra k E] {v : AbsoluteValue K ℝ} {N : ℕ}

noncomputable def evalAtFamily (T : GaussFamily k E v N) (f : MvPolynomial (Fin N) K) : E :=
  eval₂ (T.ι : K →+* E) T.a f

theorem evalAtFamily_eq_eval₂ (T : GaussFamily k E v N) (f : MvPolynomial (Fin N) K) :
    evalAtFamily T f = eval₂ (T.ι : K →+* E) T.a f := rfl

theorem valuation_coeff_le_norm_evalAtFamily (T : GaussFamily k E v N) (f : MvPolynomial (Fin N) K) (m : Fin N →₀ ℕ) :
    v (f.coeff m) ≤ ‖evalAtFamily T f‖ := by
  rw [← T.norm_ι]; exact T.gauss.2 f m

theorem exists_eq_evalAtFamily_div_of_norm_le_one (T : GaussFamily k E v N) {c : E}
    (hc : c ∈ IntermediateField.adjoin k (range T.ι ∪ range T.a)) (hn : ‖c‖ ≤ 1) :
    ∃ p q : MvPolynomial (Fin N) K, (∀ m, v (p.coeff m) ≤ 1) ∧ (∀ m, v (q.coeff m) ≤ 1) ∧
      ‖evalAtFamily T q‖ = 1 ∧ c = evalAtFamily T p / evalAtFamily T q := by
  obtain ⟨f, g, rfl⟩ := GaussPointIsometries.exists_eq_eval₂_div_of_mem_adjoin hc
  by_cases hg : eval₂ (T.ι : K →+* E) T.a g = 0
  · refine ⟨0, 1, by simp, fun m => ?_, by simp [evalAtFamily], by simp [evalAtFamily, hg]⟩
    rw [coeff_one]; split_ifs <;> simp
  · have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    obtain ⟨m, hm, hmax⟩ := GaussPointIsometries.exists_coeff_ne_zero_norm_max T.ι hg0
    have hι0 : T.ι (g.coeff m)⁻¹ ≠ 0 := by
      rw [map_inv₀]; exact inv_ne_zero ((map_ne_zero _).2 hm)
    have hevq : evalAtFamily T (C (g.coeff m)⁻¹ * g) = T.ι (g.coeff m)⁻¹ * eval₂ (T.ι : K →+* E) T.a g := by
      simp [evalAtFamily]
    have hevp : evalAtFamily T (C (g.coeff m)⁻¹ * f) = T.ι (g.coeff m)⁻¹ * eval₂ (T.ι : K →+* E) T.a f := by
      simp [evalAtFamily]
    have hq : ∀ m', v ((C (g.coeff m)⁻¹ * g).coeff m') ≤ 1 := fun m' => by
      rw [← T.norm_ι, coeff_C_mul, map_mul, norm_mul, map_inv₀, norm_inv]
      have h0 : 0 < ‖T.ι (g.coeff m)‖ := norm_pos_iff.2 ((map_ne_zero _).2 hm)
      rw [inv_mul_le_one₀ h0]
      exact hmax m'
    have hqn : ‖evalAtFamily T (C (g.coeff m)⁻¹ * g)‖ = 1 := by
      apply le_antisymm
      · exact GaussPointIsometries.norm_eval₂_le_of_norm_coeff_le T.gauss.1 zero_le_one
          (fun m' => (T.norm_ι _).trans_le (hq m'))
      · have := T.gauss.2 (C (g.coeff m)⁻¹ * g) m
        rwa [coeff_C_mul, inv_mul_cancel₀ hm, map_one, norm_one] at this
    have hdiv : eval₂ (T.ι : K →+* E) T.a f / eval₂ (T.ι : K →+* E) T.a g =
        evalAtFamily T (C (g.coeff m)⁻¹ * f) / evalAtFamily T (C (g.coeff m)⁻¹ * g) := by
      rw [hevp, hevq, mul_div_mul_left _ _ hι0]
    refine ⟨_, _, fun m' => ?_, hq, hqn, hdiv⟩
    refine (valuation_coeff_le_norm_evalAtFamily T _ m').trans ?_
    have hq0 : evalAtFamily T (C (g.coeff m)⁻¹ * g) ≠ 0 := by
      intro h; rw [h, norm_zero] at hqn; exact zero_ne_one hqn
    have : evalAtFamily T (C (g.coeff m)⁻¹ * f) =
        (eval₂ (T.ι : K →+* E) T.a f / eval₂ (T.ι : K →+* E) T.a g) *
          evalAtFamily T (C (g.coeff m)⁻¹ * g) := by
      rw [hdiv, div_mul_cancel₀ _ hq0]
    rw [this, norm_mul, hqn, mul_one]
    exact hn

end Desingularization.AbsorbingWords.GenericFamilyEvaluation
