import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IntegralCoefficientPolynomials

open Polynomial IntermediateField

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily

variable {k L : Type*} [Field k] [NormedField L] [IsUltrametricDist L] [IsAlgClosed L] [Algebra k L]

theorem exists_eq_eval_div_eval_of_mem_adjoin (F : IntermediateField k L) {G : L[X]} {θ₀ θ x : L}
    (hEqMinpolyMap : G = (minpoly F θ).map (algebraMap F L)) (hsep : IsSeparable F θ)
    (hGi : CoeffsNormLeOne G) (hθ₀F : θ₀ ∈ F) (hθ₀ : ‖θ₀‖ ≤ 1) (hθθ₀ : ‖θ - θ₀‖ < 1)
    (hG' : ‖(derivative G).eval θ‖ = 1) (hx : x ∈ F ⊔ adjoin k {θ}) (hx1 : ‖x‖ ≤ 1) :
    ∃ P₁ P₂ : L[X], (∀ i, P₁.coeff i ∈ F) ∧ CoeffsNormLeOne P₁ ∧ (∀ i, P₂.coeff i ∈ F) ∧ CoeffsNormLeOne P₂ ∧
      ‖P₂.eval θ‖ = 1 ∧ x = P₁.eval θ / P₂.eval θ := by
  classical
  have hint : IsIntegral F θ := hsep.isIntegral
  have hGm : G.Monic := hEqMinpolyMap ▸ (minpoly.monic hint).map _
  have hGθ : G.eval θ = 0 := by
    rw [hEqMinpolyMap, eval_map, ← aeval_def, minpoly.aeval]
  obtain ⟨p, hp⟩ : ∃ p : F[X], aeval θ p = x := by
    rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hx
    have : x ∈ (F⟮θ⟯).toSubalgebra := hx
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  set P := p.map (algebraMap F L) with hP
  have hPθ : P.eval θ = x := by rw [hP, eval_map, ← aeval_def, hp]
  set s := G.roots.toFinset with hs
  have hnd : G.roots.Nodup := nodup_roots (hEqMinpolyMap ▸ (show (minpoly F θ).Separable from hsep).map)
  have hcard : s.card = G.natDegree := by
    rw [hs, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  have hG0 : G ≠ 0 := hGm.ne_zero
  have hroot : ∀ r ∈ s, G.eval r = 0 := fun r hr => by
    rw [hs, Multiset.mem_toFinset, mem_roots hG0] at hr; exact hr
  have hθs : θ ∈ s := by rw [hs, Multiset.mem_toFinset, mem_roots hG0]; exact hGθ
  have hr1 : ∀ r ∈ s, ‖r‖ ≤ 1 := fun r hr => norm_root_le_one hGm hGi (hroot r hr)
  have hθ1 : ‖θ‖ ≤ 1 := hr1 θ hθs
  have hdist : ∀ r ∈ s, r ≠ θ → ‖θ - r‖ = 1 := fun r hr hne => by
    have e1 := eval_derivative_eq_eval_divByMonic_of_isRoot (G := G) (r := θ) hGθ
    have e2 := eval_divByMonic_eq_zero_of_ne_root (G := G) (r := θ) (t := r) hGθ (hroot r hr) hne
    have h3 := norm_eval_sub_eval_le (coeffsNormLeOne_divByMonic hGi hθ1) hθ1 (hr1 r hr)
    rw [e2, sub_zero, ← e1, hG'] at h3
    exact le_antisymm ((norm_sub_le_max _ _).trans
      (max_le hθ1 (hr1 r hr))) h3
  set θ₀F : F := ⟨θ₀, hθ₀F⟩ with hθ₀Fd
  set GF := minpoly F θ with hGFd
  have hGFm : GF.Monic := minpoly.monic hint
  set qF := GF /ₘ (X - C θ₀F) with hqF
  set q := G /ₘ (X - C θ₀) with hq
  have hqmap : qF.map (algebraMap F L) = q := by
    rw [hqF, map_divByMonic _ (monic_X_sub_C θ₀F), hq, hEqMinpolyMap]
    simp [hθ₀Fd]
  have hqi : CoeffsNormLeOne q := coeffsNormLeOne_divByMonic hGi hθ₀
  have hGdec : G = (X - C θ₀) * q + C (G.eval θ₀) := by
    have := modByMonic_add_div G (X - C θ₀)
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    rw [hq]; linear_combination -this
  have hρ : ‖G.eval θ₀‖ < 1 := by
    have := norm_eval_sub_eval_le hGi hθ₀ hθ1
    rw [hGθ, sub_zero] at this
    exact this.trans_lt (by rwa [norm_sub_rev])
  have hqθ : ‖q.eval θ‖ = 1 := by
    have e : (derivative G).eval θ = q.eval θ + (θ - θ₀) * (derivative q).eval θ := by
      conv_lhs => rw [hGdec]
      simp [derivative_mul]
    have h1 : ‖(θ - θ₀) * (derivative q).eval θ‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (norm_eval_le_one (coeffsNormLeOne_derivative hqi) hθ1)).trans_lt hθθ₀
    have e2 : q.eval θ = (derivative G).eval θ - (θ - θ₀) * (derivative q).eval θ := by
      rw [e]; ring
    rw [e2, norm_sub_eq_of_lt (by rwa [hG'])]
    exact hG'
  have hqr : ∀ r ∈ s, r ≠ θ → ‖q.eval r‖ = ‖G.eval θ₀‖ := fun r hr hne => by
    have e : (r - θ₀) * q.eval r + G.eval θ₀ = 0 := by
      have := hroot r hr
      rw [hGdec] at this
      simpa using this
    have h1 : ‖r - θ₀‖ = 1 := by
      have : r - θ₀ = -(θ - r) + (θ - θ₀) := by ring
      rw [this, norm_add_eq_of_lt] <;> rw [norm_neg, hdist r hr hne]
      exact hθθ₀
    have e2 : (r - θ₀) * q.eval r = -G.eval θ₀ := eq_neg_of_add_eq_zero_left e
    have := congrArg norm e2
    rwa [norm_mul, h1, one_mul, norm_neg] at this
  set Cb : ℝ := ∑ r ∈ s, ‖P.eval r‖ + 1 with hCb
  have hCb0 : 0 < Cb := by positivity
  obtain ⟨Nn, hNn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hCb0) hρ
  set R := q ^ Nn * P with hR
  have hR1 : ∀ r ∈ s, ‖R.eval r‖ ≤ 1 := fun r hr => by
    rw [hR, eval_mul, eval_pow, norm_mul, norm_pow]
    by_cases hrθ : r = θ
    · rw [hrθ, hqθ, one_pow, one_mul, hPθ]; exact hx1
    · rw [hqr r hr hrθ]
      have h1 : ‖P.eval r‖ ≤ Cb := by
        rw [hCb]
        have := Finset.single_le_sum (f := fun r => ‖P.eval r‖) (fun _ _ => norm_nonneg _) hr
        linarith
      calc ‖G.eval θ₀‖ ^ Nn * ‖P.eval r‖ ≤ Cb⁻¹ * Cb :=
            mul_le_mul hNn.le h1 (norm_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ hCb0.ne'
  set H := ∑ r ∈ s, C (R.eval r) * (G /ₘ (X - C r)) with hH
  have hHi : CoeffsNormLeOne H := fun i => by
    rw [hH, finsetSum_coeff]
    refine norm_sum_le_one _ _ fun r hr => ?_
    rw [coeff_C_mul, norm_mul]
    exact mul_le_one₀ (hR1 r hr) (norm_nonneg _) (coeffsNormLeOne_divByMonic hGi (hr1 r hr) i)
  set pF := p
  set HF := ((qF ^ Nn * pF) * derivative GF) %ₘ GF with hHF
  have hHFmap : HF.map (algebraMap F L) = (R * derivative G) %ₘ G := by
    rw [hHF, map_modByMonic _ hGFm, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      hqmap, ← derivative_map, ← hEqMinpolyMap]
  have hdeg : G.natDegree ≠ 0 := by
    intro h0
    have := hcard; rw [h0] at this
    exact Finset.notMem_empty θ (Finset.card_eq_zero.1 this ▸ hθs)
  have hHeq : H = (R * derivative G) %ₘ G := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ s (fun t ht => ?_) ?_
    · rw [hH, eval_finsetSum, Finset.sum_eq_single t]
      · rw [eval_mul, eval_C, ← eval_derivative_eq_eval_divByMonic_of_isRoot (hroot t ht)]
        have := modByMonic_add_div (R * derivative G) G
        have e := congrArg (eval t) this
        rw [eval_add, eval_mul, hroot t ht, zero_mul, add_zero, eval_mul] at e
        exact e.symm
      · intro r hr hne
        rw [eval_mul, eval_divByMonic_eq_zero_of_ne_root (hroot r hr) (hroot t ht) (Ne.symm hne), mul_zero]
      · intro h; exact absurd ht h
    · rw [hcard, max_lt_iff]
      refine ⟨?_, natDegree_modByMonic_lt _ hGm ?_⟩
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := G.natDegree - 1)
          fun r hr => ?_) (by omega)
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]
      · intro h1; apply hdeg; rw [h1, natDegree_one]
  refine ⟨HF.map (algebraMap F L), (qF ^ Nn * derivative GF).map (algebraMap F L),
    fun i => by rw [coeff_map]; exact (HF.coeff i).2, ?_,
    fun i => by rw [coeff_map]; exact ((qF ^ Nn * derivative GF).coeff i).2, ?_, ?_, ?_⟩
  · rw [hHFmap, ← hHeq]; exact hHi
  · rw [Polynomial.map_mul, Polynomial.map_pow, hqmap, ← derivative_map, ← hEqMinpolyMap]
    exact coeffsNormLeOne_mul (coeffsNormLeOne_pow hqi _) (coeffsNormLeOne_derivative hGi)
  · rw [Polynomial.map_mul, Polynomial.map_pow, hqmap, ← derivative_map, ← hEqMinpolyMap, eval_mul, eval_pow,
      norm_mul, norm_pow, hqθ, hG', one_pow, one_mul]
  · have hne : ((qF ^ Nn * derivative GF).map (algebraMap F L)).eval θ ≠ 0 := by
      rw [Polynomial.map_mul, Polynomial.map_pow, hqmap, ← derivative_map, ← hEqMinpolyMap, eval_mul,
        eval_pow]
      intro h0
      have := congrArg norm h0
      rw [norm_mul, norm_pow, hqθ, hG', one_pow, one_mul, norm_zero] at this
      exact one_ne_zero this
    rw [eq_div_iff hne, hHFmap, ← hHeq]
    have e : H.eval θ = R.eval θ * (derivative G).eval θ := by
      rw [hHeq]
      have := modByMonic_add_div (R * derivative G) G
      have e := congrArg (eval θ) this
      rw [eval_add, eval_mul, hGθ, zero_mul, add_zero, eval_mul] at e
      exact e
    rw [e, Polynomial.map_mul, Polynomial.map_pow, hqmap, ← derivative_map, ← hEqMinpolyMap, eval_mul,
      eval_pow, hR, eval_mul, eval_pow, hPθ]
    ring

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
