import Foliation.AllRanks.Local.Splitting.UnitEigenvalue

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem riccati_graph_nabla_stable (D : Derivation k Ω Ω) {d₁ d₂ : ℕ} (G' : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (C : Matrix (Fin d₁) (Fin d₂) Ω)
    (h : entrywiseDeriv D C + C * G'.toBlocks₂₂ - G'.toBlocks₁₁ * C = -G'.toBlocks₁₂ + C * G'.toBlocks₂₁ * C) :
    entrywiseDeriv D (upperGraphRows C) + upperGraphRows C * G' = (G'.toBlocks₁₁ + C * G'.toBlocks₂₁) * upperGraphRows C := by
  have hG : G' = Matrix.fromBlocks G'.toBlocks₁₁ G'.toBlocks₁₂ G'.toBlocks₂₁ G'.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks G').symm
  conv_lhs => rw [upperGraphRows, hG]
  rw [upperGraphRows, entrywiseDeriv_fromCols, entrywiseDeriv_one', Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, fromCols_add_fromCols']
  simp only [Matrix.one_mul, Matrix.mul_one, zero_add]
  congr 1
  rw [Matrix.add_mul, ← sub_eq_zero]
  rw [show entrywiseDeriv D C + (G'.toBlocks₁₂ + C * G'.toBlocks₂₂) - (G'.toBlocks₁₁ * C + C * G'.toBlocks₂₁ * C) =
    (entrywiseDeriv D C + C * G'.toBlocks₂₂ - G'.toBlocks₁₁ * C) - (-G'.toBlocks₁₂ + C * G'.toBlocks₂₁ * C) by abel,
    h, sub_self]

theorem exists_stable_subspace_integral_factor {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h6 : LatticeInterSubspaceSummand Ω)
    {D : Derivation k Ω Ω} {s : ℝ} (hlev : IsAdmissibleLevel F D s) {q : ℕ} (G : Matrix (Fin q) (Fin q) Ω)
    (hInt : IsIntegralMatrix (F.valuePow (-s) • G)) (P₁ P₂ : Polynomial Ω) (hip1 : IsIntegralPoly P₁) (hip2 : IsIntegralPoly P₂)
    (hcop : IsCoprimeResidue P₁ P₂) (hcong : PolyResidueEq (F.valuePow (-s) • G).charpoly (P₁ * P₂)) (lam : Ω)
    (hlam : (F.valuePow (-s) • G).charpoly.IsRoot lam) (hP₁lam : P₁.eval lam = 0) :
    ∃ (d₁ : ℕ) (f₁ : Matrix (Fin d₁) (Fin q) Ω) (Z : Matrix (Fin d₁) (Fin d₁) Ω), 0 < d₁ ∧
      LinearIndependent Ω f₁ ∧ entrywiseDeriv D f₁ + f₁ * G = Z * f₁ ∧ IsIntegralMatrix (F.valuePow (-s) • Z) ∧
      IsSmallMatrix (aeval (F.valuePow (-s) • Z) P₁) := by
  classical
  have : CompleteSpace Ω := hStd.1.2.2.completeSpace
  set A := F.valuePow (-s) • G with hAdef
  have hx : F.valuePow (-s) ≠ 0 := hStd.2.valuePow_ne_zero (-s) (Submodule.neg_mem _ hlev.2.1)
  obtain ⟨Pi, a, b, hPi, hPP, hAPi, ha, hb, hK1, hK2, hK3, hK4⟩ := exists_idempotent_of_isCoprimeResidue A hInt P₁ P₂ hip1 hip2 hcop hcong
  obtain ⟨d₁, d₂, E₁, E₂, Rinv, hE1, hE2, hRi, hRinvi, hRR, hRR'⟩ := exists_latticeBasis_adapted_idempotent h6 Pi hPi hPP
  set R := Matrix.fromRows E₁ E₂ with hRdef
  set GR := gaugeTransform D G R Rinv with hGR
  obtain ⟨hARi, hb12, hb21, hSy, hSy', hs1⟩ := blocks_scaledConnMatrix_adapted hStd hlev G hInt Pi hAPi E₁ E₂ Rinv hE1 hE2 hRi hRinvi
    hRR hRR' P₁ P₂ hip1 hip2 hcop hK1 hK2
  obtain ⟨Cs, ⟨hCss, hCseq⟩, -⟩ := riccati_existsUnique_small K F hStd D s hlev d₂ d₁ _ _ _ _ (fun a b => hARi _ _)
    (fun a b => hARi _ _) hb21 hb12 hSy'
  have hC1 := (riccati_unscale₁ D _ hx GR Cs).1 hCseq
  set Z := GR.toBlocks₁₁ + Cs * GR.toBlocks₂₁ with hZ
  have hW := riccati_graph_nabla_stable D GR Cs hC1
  refine ⟨d₁, upperGraphRows Cs * R, Z, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_contra h0
    have hd0 : d₁ = 0 := by omega
    obtain ⟨c, hci, ⟨i₀, hi₀⟩, hc⟩ := exists_integral_left_eigenvector A hlam
    have hcP : c ᵥ* aeval A P₁ = 0 := by rw [vecMul_aeval_of_left_eigenvector A hc, hP₁lam, zero_smul]
    have hsm : IsInMaximalIdealVector (c ᵥ* (1 - Pi)) := by
      have e : (1 : Matrix (Fin q) (Fin q) Ω) - Pi = aeval A P₁ * aeval A a +
          ((1 - Pi) - aeval A P₁ * aeval A a) := by abel
      rw [e, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hcP, Matrix.zero_vecMul, zero_add]
      exact isInMaximalIdealVector_vecMul_isSmallMatrix hci hK3
    have hcPi : c ᵥ* Pi = 0 := by
      have hsplit : c = (fun i => (c ᵥ* Rinv) (Sum.inl i)) ᵥ* E₁ + (fun i => (c ᵥ* Rinv) (Sum.inr i)) ᵥ* E₂ := by
        rw [← vecMul_fromRows, Matrix.vecMul_vecMul, hRR, Matrix.vecMul_one]
      have hE1z : (fun i => (c ᵥ* Rinv) (Sum.inl i)) ᵥ* E₁ = 0 := by
        subst hd0; ext j; simp [Matrix.vecMul, dotProduct]
      have hM2 : E₂ * Pi = 0 := by ext b j; exact congrFun (hE2 b) j
      rw [hsplit, hE1z, zero_add, Matrix.vecMul_vecMul, hM2, Matrix.vecMul_zero]
    have := hsm i₀
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, hcPi, sub_zero, hi₀] at this
    exact lt_irrefl _ this
  · show LinearIndependent Ω (fun i => (upperGraphRows Cs * R) i)
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c ᵥ* (upperGraphRows Cs * R) = 0 := by rw [Matrix.vecMul_eq_sum]; exact hc
    have h1 := congrArg (· ᵥ* Rinv) h0
    simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, hRR', Matrix.mul_one, Matrix.zero_vecMul] at h1
    have := congrFun h1 (Sum.inl i)
    simpa [upperGraphRows, Matrix.vecMul, dotProduct, Matrix.one_apply] using this
  · rw [entrywiseDeriv_mul_rect, Matrix.mul_assoc (upperGraphRows Cs) R G]
    have hk : (entrywiseDeriv D (upperGraphRows Cs) + upperGraphRows Cs * GR) * R = entrywiseDeriv D (upperGraphRows Cs) * R + upperGraphRows Cs * entrywiseDeriv D R + upperGraphRows Cs * (R * G) := by
      rw [Matrix.add_mul, Matrix.mul_assoc (upperGraphRows Cs) GR R, hGR, gaugeTransform_mul D G R Rinv hRR, Matrix.mul_add, ← add_assoc]
    rw [← hk, hW, Matrix.mul_assoc]
  · have e : F.valuePow (-s) • Z = (F.valuePow (-s) • GR).toBlocks₁₁ + Cs * (F.valuePow (-s) • GR).toBlocks₂₁ := by
      rw [hZ, smul_add, show (F.valuePow (-s) • GR).toBlocks₂₁ = F.valuePow (-s) • GR.toBlocks₂₁ by ext; rfl,
        Matrix.mul_smul]; rfl
    rw [e]
    exact isIntegralMatrix_add (fun i j => hARi _ _) (isIntegralMatrix_of_isSmallMatrix (isSmallMatrix_mul_isIntegralMatrix hCss (isIntegralMatrix_of_isSmallMatrix hb21)))
  · have e : F.valuePow (-s) • Z = (F.valuePow (-s) • GR).toBlocks₁₁ + Cs * (F.valuePow (-s) • GR).toBlocks₂₁ := by
      rw [hZ, smul_add, show (F.valuePow (-s) • GR).toBlocks₂₁ = F.valuePow (-s) • GR.toBlocks₂₁ by ext; rfl,
        Matrix.mul_smul]; rfl
    have hi11 : IsIntegralMatrix (F.valuePow (-s) • GR).toBlocks₁₁ := fun i j => hARi _ _
    have hsm : IsSmallMatrix (Cs * (F.valuePow (-s) • GR).toBlocks₂₁) := isSmallMatrix_mul_isIntegralMatrix hCss (isIntegralMatrix_of_isSmallMatrix hb21)
    have hiZ : IsIntegralMatrix (F.valuePow (-s) • Z) := by rw [e]; exact isIntegralMatrix_add hi11 (isIntegralMatrix_of_isSmallMatrix hsm)
    have h1 := isSmallMatrix_aeval_sub hiZ hi11 (by rw [e, add_sub_cancel_left]; exact hsm) P₁ hip1
    have := isSmallMatrix_add h1 hs1
    rwa [sub_add_cancel] at this

end Foliation.AllRanks.Local.Splitting
