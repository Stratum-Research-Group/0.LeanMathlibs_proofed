import Desingularization.Ultralimits.IntegralMatrixProduct

open Matrix Filter Topology

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
variable {A B : ℕ → Matrix (Fin j) (Fin j) P} {c : ℝ}

lemma vecMul_eq_mul_apply (M M' : Matrix (Fin j) (Fin j) P) (i : Fin j) : M i ᵥ* M' = (M * M') i := by
  ext b; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

lemma norm_pi_single_one (a : Fin j) : ‖(Pi.single a (1 : P) : Fin j → P)‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  · have := norm_le_pi_norm (Pi.single a (1 : P) : Fin j → P) a
    simpa using this

lemma IntegralMatrixProductSeq.supNormVecMulInv_row_le (h : IntegralMatrixProductSeq A B c) (m : ℕ) (i : Fin j) : supNormVecMulInv A (A m i) ≤ normDet A m / infNormDet A := by
  have hg := h.infNormDet_pos
  have hgm := h.infNormDet_le_normDet m
  apply h.supNormVecMulInv_le
  intro n
  rw [vecMul_eq_mul_apply]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hg.le)).2 fun b => ?_
  rcases le_total n m with hnm | hmn
  · obtain ⟨C, hC, hCe⟩ := h.exists_isIntegralMatrix_mul_eq n (m - n)
    rw [Nat.add_sub_cancel' hnm] at hCe
    have e : A m * (A n)⁻¹ = C := by
      rw [hCe, Matrix.mul_assoc, mul_nonsing_inv _ (h.isUnit_det n), Matrix.mul_one]
    rw [e]
    exact (hC i b).trans ((one_le_div hg).2 hgm)
  · obtain ⟨C, hC, hCe⟩ := h.exists_isIntegralMatrix_mul_eq m (n - m)
    rw [Nat.add_sub_cancel' hmn] at hCe
    have hdc : (A n).det = C.det * (A m).det := by rw [hCe, det_mul]
    have e : A m * (A n)⁻¹ = C⁻¹ := by
      rw [hCe, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ (h.isUnit_det m), Matrix.one_mul]
    rw [e]
    refine (norm_inv_apply_le_norm_det_inv hC i b).trans ?_
    have hC' : ‖C.det‖ = normDet A n / normDet A m := by
      simp only [normDet]
      rw [hdc, norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (h.det_ne_zero m))]
    rw [hC', inv_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hg (h.infNormDet_le_normDet n)

theorem IntegralMatrixProductSeq.exists_mul_inv_integral_norm_det_near_one (h : IntegralMatrixProductSeq A B c) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∃ Ω : Matrix (Fin j) (Fin j) P, (∀ n a b, ‖(Ω * (A n)⁻¹) a b‖ ≤ 1) ∧
      ∀ γ : ℝ, γ < 1 → ∃ n, γ ≤ ‖(Ω * (A n)⁻¹).det‖ := by
  obtain ⟨ω, hω⟩ := exists_isOrthonormal h.isUltrametricNorm_supNormVecMulInv hsph honto j le_rfl
  have hone : ∀ a, supNormVecMulInv A (ω a) = 1 := by
    intro a
    have := hω (Pi.single a 1)
    rw [norm_pi_single_one] at this
    rwa [show ∑ i, (Pi.single a (1 : P) : Fin j → P) i • ω i = ω a by
      simp [Pi.single_apply]] at this
  have key : ∀ m, (infNormDet A / normDet A m) ^ j ≤ ‖(Matrix.of ω * (A m)⁻¹).det‖ := by
    intro m
    have hM : ∀ i, ∃ r : Fin j → P, A m i = ∑ k, r k • ω k := fun i => exists_eq_sum_smul_of_isOrthonormal h.isUltrametricNorm_supNormVecMulInv hω (A m i)
    choose M₀ hM using hM
    set M : Matrix (Fin j) (Fin j) P := Matrix.of M₀ with hMdef
    have hAM : A m = M * Matrix.of ω := by
      ext i b
      rw [hM i]
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    have hMle : ∀ i k, ‖M i k‖ ≤ normDet A m / infNormDet A := fun i k =>
      (norm_le_pi_norm (M₀ i) k).trans (by rw [← hω (M₀ i), ← hM i]; exact h.supNormVecMulInv_row_le m i)
    have hdM := norm_det_le_prod M (fun _ => normDet A m / infNormDet A)
      (fun _ => div_nonneg (norm_nonneg _) h.infNormDet_pos.le) hMle
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdM
    have hdA : (A m).det = M.det * (Matrix.of ω).det := by rw [hAM, det_mul]
    have hne := h.det_ne_zero m
    rw [hdA] at hne
    have hMne : M.det ≠ 0 := left_ne_zero_of_mul hne
    have hΩne : (Matrix.of ω).det ≠ 0 := right_ne_zero_of_mul hne
    have e : (Matrix.of ω * (A m)⁻¹).det = M.det⁻¹ := by
      rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hdA]
      field_simp
    rw [e, norm_inv]
    calc (infNormDet A / normDet A m) ^ j = ((normDet A m / infNormDet A) ^ j)⁻¹ := by rw [← inv_pow, inv_div]
      _ ≤ ‖M.det‖⁻¹ := inv_anti₀ (norm_pos_iff.2 hMne) hdM
  refine ⟨Matrix.of ω, fun n a b => ?_, fun γ hγ => ?_⟩
  · have hrow : ω a ᵥ* (A n)⁻¹ = (Matrix.of ω * (A n)⁻¹) a := vecMul_eq_mul_apply (Matrix.of ω) _ a
    calc ‖(Matrix.of ω * (A n)⁻¹) a b‖ = ‖(ω a ᵥ* (A n)⁻¹) b‖ := by rw [hrow]
      _ ≤ ‖ω a ᵥ* (A n)⁻¹‖ := norm_le_pi_norm _ b
      _ ≤ supNormVecMulInv A (ω a) := h.norm_vecMul_inv_le_supNormVecMulInv _ n
      _ = 1 := hone a
  · have ht : Tendsto (normDet A) atTop (𝓝 (infNormDet A)) := tendsto_atTop_ciInf h.antitone_normDet h.bddBelow_range_normDet
    have ht2 : Tendsto (fun m => (infNormDet A / normDet A m) ^ j) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := infNormDet A)).div ht h.infNormDet_pos.ne'
      rw [div_self h.infNormDet_pos.ne'] at this
      simpa using this.pow j
    obtain ⟨m, hm⟩ := (ht2.eventually (lt_mem_nhds hγ)).exists
    exact ⟨m, hm.le.trans (key m)⟩

end Desingularization.Ultralimits.UltralimitNorm
