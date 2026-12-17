import Foliation.AllRanks.Local.Splitting.AdaptedLatticeBasis

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem blocks_scaledConnMatrix_adapted {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {D : Derivation k Ω Ω} {s : ℝ}
    (hlev : IsAdmissibleLevel F D s) {q d₁ d₂ : ℕ} (G : Matrix (Fin q) (Fin q) Ω) (hInt : IsIntegralMatrix (F.valuePow (-s) • G))
    (Pi : Matrix (Fin q) (Fin q) Ω) (hAPi : (F.valuePow (-s) • G) * Pi = Pi * (F.valuePow (-s) • G))
    (E₁ : Matrix (Fin d₁) (Fin q) Ω) (E₂ : Matrix (Fin d₂) (Fin q) Ω) (Rinv : Matrix (Fin q) (Fin d₁ ⊕ Fin d₂) Ω)
    (hE1 : ∀ a, E₁ a ᵥ* Pi = E₁ a) (hE2 : ∀ b, E₂ b ᵥ* Pi = 0) (hRi : IsIntegralMatrix (Matrix.fromRows E₁ E₂))
    (hRinvi : IsIntegralMatrix Rinv) (hRR : Rinv * Matrix.fromRows E₁ E₂ = 1) (hRR' : Matrix.fromRows E₁ E₂ * Rinv = 1)
    (P₁ P₂ : Polynomial Ω) (hip1 : IsIntegralPoly P₁) (hip2 : IsIntegralPoly P₂) (hcop : IsCoprimeResidue P₁ P₂)
    (hK1 : IsSmallMatrix (Pi * aeval (F.valuePow (-s) • G) P₁)) (hK2 : IsSmallMatrix ((1 - Pi) * aeval (F.valuePow (-s) • G) P₂)) :
    IsIntegralMatrix (F.valuePow (-s) • gaugeTransform D G (Matrix.fromRows E₁ E₂) Rinv) ∧
      IsSmallMatrix (F.valuePow (-s) • gaugeTransform D G (Matrix.fromRows E₁ E₂) Rinv).toBlocks₁₂ ∧
      IsSmallMatrix (F.valuePow (-s) • gaugeTransform D G (Matrix.fromRows E₁ E₂) Rinv).toBlocks₂₁ ∧
      ResidualSylvesterInjective (F.valuePow (-s) • gaugeTransform D G (Matrix.fromRows E₁ E₂) Rinv).toBlocks₁₁
        (F.valuePow (-s) • gaugeTransform D G (Matrix.fromRows E₁ E₂) Rinv).toBlocks₂₂ ∧
      ResidualSylvesterInjective (F.valuePow (-s) • gaugeTransform D G (Matrix.fromRows E₁ E₂) Rinv).toBlocks₂₂
        (F.valuePow (-s) • gaugeTransform D G (Matrix.fromRows E₁ E₂) Rinv).toBlocks₁₁ ∧
      IsSmallMatrix (aeval (F.valuePow (-s) • gaugeTransform D G (Matrix.fromRows E₁ E₂) Rinv).toBlocks₁₁ P₁) := by
  classical
  set R := Matrix.fromRows E₁ E₂ with hRdef
  set A := F.valuePow (-s) • G with hAdef
  set S := (F.valuePow (-s) • entrywiseDeriv D R) * Rinv with hSdef
  set C0 := R * A * Rinv with hC0
  have hS : IsSmallMatrix S := isSmallMatrix_mul_isIntegralMatrix (fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact norm_scaled_derivation_lt_one hStd hlev (hRi i j)) hRinvi
  have hC0i : IsIntegralMatrix C0 := isIntegralMatrix_mul' (isIntegralMatrix_mul' hRi hInt) hRinvi
  have hAR : F.valuePow (-s) • gaugeTransform D G R Rinv = S + C0 := by
    rw [hSdef, hC0, hAdef, gaugeTransform, Matrix.add_mul, smul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hARi : IsIntegralMatrix (F.valuePow (-s) • gaugeTransform D G R Rinv) := by rw [hAR]; exact isIntegralMatrix_add (isIntegralMatrix_of_isSmallMatrix hS) hC0i

  have hcz := coords_eq_zero_of_adapted Pi E₁ E₂ Rinv hE1 hE2 hRR hRR'
  have hC0row : ∀ i, C0 i = (R i ᵥ* A) ᵥ* Rinv := fun i => by
    ext j; simp [hC0, Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_mul, _root_.mul_assoc]
  have hC12 : C0.toBlocks₁₂ = 0 := by
    ext a b
    show C0 (Sum.inl a) (Sum.inr b) = 0
    rw [hC0row]
    refine (hcz _).1 ?_ b
    change (E₁ a ᵥ* A) ᵥ* Pi = E₁ a ᵥ* A
    rw [Matrix.vecMul_vecMul, hAPi, ← Matrix.vecMul_vecMul, hE1]
  have hC21 : C0.toBlocks₂₁ = 0 := by
    ext b a
    show C0 (Sum.inr b) (Sum.inl a) = 0
    rw [hC0row]
    refine (hcz _).2 ?_ a
    change (E₂ b ᵥ* A) ᵥ* Pi = 0
    rw [Matrix.vecMul_vecMul, hAPi, ← Matrix.vecMul_vecMul, hE2, Matrix.zero_vecMul]
  have hb12 : IsSmallMatrix (F.valuePow (-s) • gaugeTransform D G R Rinv).toBlocks₁₂ := by
    rw [hAR]; intro a b
    have := hS (Sum.inl a) (Sum.inr b)
    have h0 := congrFun (congrFun hC12 a) b
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply] at h0 ⊢
    rw [h0, add_zero]; exact this
  have hb21 : IsSmallMatrix (F.valuePow (-s) • gaugeTransform D G R Rinv).toBlocks₂₁ := by
    rw [hAR]; intro b a
    have := hS (Sum.inr b) (Sum.inl a)
    have h0 := congrFun (congrFun hC21 b) a
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply] at h0 ⊢
    rw [h0, add_zero]; exact this

  have hconj : ∀ p, aeval C0 p = R * aeval A p * Rinv := fun p => aeval_conj R Rinv hRR' hRR A p
  obtain ⟨hbl1, -⟩ := aeval_toBlocks_of_blockDiagonal C0 hC12 hC21 P₁
  obtain ⟨-, hbl2⟩ := aeval_toBlocks_of_blockDiagonal C0 hC12 hC21 P₂
  have hdiff11 : IsSmallMatrix ((F.valuePow (-s) • gaugeTransform D G R Rinv).toBlocks₁₁ - C0.toBlocks₁₁) := by
    rw [hAR]; intro a b; simpa [Matrix.toBlocks₁₁] using hS (Sum.inl a) (Sum.inl b)
  have hdiff22 : IsSmallMatrix ((F.valuePow (-s) • gaugeTransform D G R Rinv).toBlocks₂₂ - C0.toBlocks₂₂) := by
    rw [hAR]; intro a b; simpa [Matrix.toBlocks₂₂] using hS (Sum.inr a) (Sum.inr b)
  have hi11 : IsIntegralMatrix (F.valuePow (-s) • gaugeTransform D G R Rinv).toBlocks₁₁ := fun a b => hARi _ _
  have hi22 : IsIntegralMatrix (F.valuePow (-s) • gaugeTransform D G R Rinv).toBlocks₂₂ := fun a b => hARi _ _
  have hc11 : IsIntegralMatrix C0.toBlocks₁₁ := fun a b => hC0i _ _
  have hc22 : IsIntegralMatrix C0.toBlocks₂₂ := fun a b => hC0i _ _
  have hs1 : IsSmallMatrix (aeval (F.valuePow (-s) • gaugeTransform D G R Rinv).toBlocks₁₁ P₁) := by
    have h1 := isSmallMatrix_aeval_sub hi11 hc11 hdiff11 P₁ hip1
    have h2 : IsSmallMatrix (aeval C0.toBlocks₁₁ P₁) := by
      rw [← hbl1, hconj]
      intro a b
      show ‖(R * aeval A P₁ * Rinv) (Sum.inl a) (Sum.inl b)‖ < 1
      have hrow : (R * aeval A P₁ * Rinv) (Sum.inl a) = (E₁ a ᵥ* (Pi * aeval A P₁)) ᵥ* Rinv := by
        rw [← Matrix.vecMul_vecMul, hE1]
        ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_mul, _root_.mul_assoc, hRdef]
      rw [hrow]
      exact isInMaximalIdealVector_vecMul_isIntegralMatrix (fun j => by
        simp only [Matrix.vecMul, dotProduct]
        refine norm_sum_lt_one_of_forall_lt_one _ _ fun x _ => ?_
        rw [norm_mul]
        calc ‖E₁ a x‖ * ‖(Pi * aeval A P₁) x j‖ ≤ 1 * ‖(Pi * aeval A P₁) x j‖ :=
              mul_le_mul_of_nonneg_right (hRi (Sum.inl a) x) (norm_nonneg _)
          _ < 1 := by rw [_root_.one_mul]; exact hK1 x j) hRinvi (Sum.inl b)
    have := isSmallMatrix_add h1 h2
    rwa [sub_add_cancel] at this
  have hs2 : IsSmallMatrix (aeval (F.valuePow (-s) • gaugeTransform D G R Rinv).toBlocks₂₂ P₂) := by
    have h1 := isSmallMatrix_aeval_sub hi22 hc22 hdiff22 P₂ hip2
    have h2 : IsSmallMatrix (aeval C0.toBlocks₂₂ P₂) := by
      rw [← hbl2, hconj]
      intro a b
      show ‖(R * aeval A P₂ * Rinv) (Sum.inr a) (Sum.inr b)‖ < 1
      have hE2' : E₂ a ᵥ* (1 - Pi) = E₂ a := by rw [Matrix.vecMul_sub, Matrix.vecMul_one, hE2, sub_zero]
      have hrow : (R * aeval A P₂ * Rinv) (Sum.inr a) = (E₂ a ᵥ* ((1 - Pi) * aeval A P₂)) ᵥ* Rinv := by
        rw [← Matrix.vecMul_vecMul, hE2']
        ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_mul, _root_.mul_assoc, hRdef]
      rw [hrow]
      exact isInMaximalIdealVector_vecMul_isIntegralMatrix (fun j => by
        simp only [Matrix.vecMul, dotProduct]
        refine norm_sum_lt_one_of_forall_lt_one _ _ fun x _ => ?_
        rw [norm_mul]
        calc ‖E₂ a x‖ * ‖((1 - Pi) * aeval A P₂) x j‖ ≤ 1 * ‖((1 - Pi) * aeval A P₂) x j‖ :=
              mul_le_mul_of_nonneg_right (hRi (Sum.inr a) x) (norm_nonneg _)
          _ < 1 := by rw [_root_.one_mul]; exact hK2 x j) hRinvi (Sum.inr b)
    have := isSmallMatrix_add h1 h2
    rwa [sub_add_cancel] at this
  exact ⟨hARi, hb12, hb21, sylv_of_isCoprimeResidue hi11 hi22 P₁ P₂ hip2 hcop hs1 hs2,
    sylv_of_isCoprimeResidue' hi11 hi22 P₁ P₂ hip1 hcop hs1 hs2, hs1⟩

end Foliation.AllRanks.Local.Splitting
