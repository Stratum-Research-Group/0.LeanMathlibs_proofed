import Desingularization.Ultralimits.IntegralMatrix
import Desingularization.Ultralimits.OrthonormalExtension

open Matrix

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure IntegralMatrixProductSeq (A B : ℕ → Matrix (Fin j) (Fin j) P) (c : ℝ) : Prop where
  pos : 0 < c
  intA : ∀ n, IsIntegralMatrix (A n)
  intB : ∀ n, IsIntegralMatrix (B n)
  step : ∀ n, A (n + 1) = B n * A n
  hdet : ∀ n, c ≤ ‖(A n).det‖

variable {A B : ℕ → Matrix (Fin j) (Fin j) P} {c : ℝ}

lemma IntegralMatrixProductSeq.det_ne_zero (h : IntegralMatrixProductSeq A B c) (n : ℕ) : (A n).det ≠ 0 := by
  intro h0
  have := h.hdet n
  rw [h0, norm_zero] at this
  linarith [h.pos]

lemma IntegralMatrixProductSeq.isUnit_det (h : IntegralMatrixProductSeq A B c) (n : ℕ) : IsUnit (A n).det :=
  isUnit_iff_ne_zero.2 (h.det_ne_zero n)

lemma IntegralMatrixProductSeq.exists_isIntegralMatrix_mul_eq (h : IntegralMatrixProductSeq A B c) (m d : ℕ) : ∃ C, IsIntegralMatrix C ∧ A (m + d) = C * A m := by
  induction d with
  | zero => exact ⟨1, isIntegralMatrix_one, by simp⟩
  | succ d ih =>
    obtain ⟨C, hC, hm⟩ := ih
    refine ⟨B (m + d) * C, isIntegralMatrix_mul (h.intB _) hC, ?_⟩
    rw [← add_assoc, h.step, hm, Matrix.mul_assoc]

noncomputable def normDet (A : ℕ → Matrix (Fin j) (Fin j) P) (n : ℕ) : ℝ := ‖(A n).det‖

lemma IntegralMatrixProductSeq.antitone_normDet (h : IntegralMatrixProductSeq A B c) : Antitone (normDet A) := by
  refine antitone_nat_of_succ_le fun n => ?_
  simp only [normDet]
  rw [h.step, det_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_det_le_one_of_isIntegralMatrix (h.intB n))

lemma IntegralMatrixProductSeq.bddBelow_range_normDet (h : IntegralMatrixProductSeq A B c) : BddBelow (Set.range (normDet A)) :=
  ⟨c, by rintro _ ⟨n, rfl⟩; exact h.hdet n⟩

noncomputable def infNormDet (A : ℕ → Matrix (Fin j) (Fin j) P) : ℝ := ⨅ n, normDet A n

lemma IntegralMatrixProductSeq.le_infNormDet (h : IntegralMatrixProductSeq A B c) : c ≤ infNormDet A := le_ciInf fun n => h.hdet n

lemma IntegralMatrixProductSeq.infNormDet_pos (h : IntegralMatrixProductSeq A B c) : 0 < infNormDet A := h.pos.trans_le h.le_infNormDet

lemma IntegralMatrixProductSeq.infNormDet_le_normDet (h : IntegralMatrixProductSeq A B c) (n : ℕ) : infNormDet A ≤ normDet A n := ciInf_le h.bddBelow_range_normDet n

lemma IntegralMatrixProductSeq.norm_inv_apply_le_inv (h : IntegralMatrixProductSeq A B c) (n : ℕ) (a b : Fin j) : ‖(A n)⁻¹ a b‖ ≤ c⁻¹ :=
  (norm_inv_apply_le_norm_det_inv (h.intA n) a b).trans (inv_anti₀ h.pos (h.hdet n))

noncomputable def supNormVecMulInv (A : ℕ → Matrix (Fin j) (Fin j) P) (x : Fin j → P) : ℝ := ⨆ n, ‖x ᵥ* (A n)⁻¹‖

lemma IntegralMatrixProductSeq.bddAbove_range_norm_vecMul_inv (h : IntegralMatrixProductSeq A B c) (x : Fin j → P) : BddAbove (Set.range fun n => ‖x ᵥ* (A n)⁻¹‖) :=
  ⟨‖x‖ * c⁻¹, by
    rintro _ ⟨n, rfl⟩
    exact norm_vecMul_le_mul x _ (inv_nonneg.2 h.pos.le) (h.norm_inv_apply_le_inv n)⟩

lemma IntegralMatrixProductSeq.norm_vecMul_inv_le_supNormVecMulInv (h : IntegralMatrixProductSeq A B c) (x : Fin j → P) (n : ℕ) : ‖x ᵥ* (A n)⁻¹‖ ≤ supNormVecMulInv A x :=
  le_ciSup (h.bddAbove_range_norm_vecMul_inv x) n

lemma IntegralMatrixProductSeq.supNormVecMulInv_le (h : IntegralMatrixProductSeq A B c) (x : Fin j → P) {R : ℝ} (hR : ∀ n, ‖x ᵥ* (A n)⁻¹‖ ≤ R) :
    supNormVecMulInv A x ≤ R :=
  ciSup_le hR

lemma IntegralMatrixProductSeq.isUltrametricNorm_supNormVecMulInv (h : IntegralMatrixProductSeq A B c) : IsUltrametricNorm (supNormVecMulInv A) where
  add x y := h.supNormVecMulInv_le _ fun n => by
    rw [Matrix.add_vecMul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h.norm_vecMul_inv_le_supNormVecMulInv x n) (h.norm_vecMul_inv_le_supNormVecMulInv y n))
  smul a x := by
    simp only [supNormVecMulInv, Matrix.smul_vecMul, norm_smul]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
  pos x hx := by
    have h1 : x = (x ᵥ* (A 0)⁻¹) ᵥ* A 0 := by
      rw [vecMul_vecMul, nonsing_inv_mul _ (h.isUnit_det 0), vecMul_one]
    have h2 : ‖x‖ ≤ ‖x ᵥ* (A 0)⁻¹‖ := by
      conv_lhs => rw [h1]
      exact norm_vecMul_le_of_isIntegralMatrix _ (h.intA 0)
    exact (norm_pos_iff.2 hx).trans_le (h2.trans (h.norm_vecMul_inv_le_supNormVecMulInv x 0))

end Desingularization.Ultralimits.UltralimitNorm
