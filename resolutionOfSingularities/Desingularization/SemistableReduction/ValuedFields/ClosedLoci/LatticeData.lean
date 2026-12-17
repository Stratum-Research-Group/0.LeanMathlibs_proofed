import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.IntegralMatrix
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.OrthonormalExtension
open Matrix

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure LatticeData (A B : ℕ → Matrix (Fin j) (Fin j) P) (c : ℝ) : Prop where
  pos : 0 < c
  intA : ∀ n, integralModule (A n)
  intB : ∀ n, integralModule (B n)
  step : ∀ n, A (n + 1) = B n * A n
  hdet : ∀ n, c ≤ ‖(A n).det‖

variable {A B : ℕ → Matrix (Fin j) (Fin j) P} {c : ℝ}

lemma LatticeData.det_ne_zero (h : LatticeData A B c) (n : ℕ) : (A n).det ≠ 0 := by
  intro h0
  have hc := h.hdet n
  rw [h0, norm_zero] at hc
  linarith [h.pos]

lemma LatticeData.isUnit (h : LatticeData A B c) (n : ℕ) : IsUnit (A n).det :=
  isUnit_iff_ne_zero.2 (h.det_ne_zero n)

lemma LatticeData.isChain (h : LatticeData A B c) (m d : ℕ) : ∃ C, integralModule C ∧ A (m + d) = C * A m := by
  induction d with
  | zero => exact ⟨1, one_integral, by simp⟩
  | succ d ih =>
    obtain ⟨C, hC, hm⟩ := ih
    refine ⟨B (m + d) * C, mul_integral (h.intB _) hC, ?_⟩
    rw [← add_assoc, h.step, hm, Matrix.mul_assoc]

noncomputable def gamma (A : ℕ → Matrix (Fin j) (Fin j) P) (n : ℕ) : ℝ := ‖(A n).det‖

lemma LatticeData.antitone (h : LatticeData A B c) : Antitone (gamma A) := by
  refine antitone_nat_of_succ_le fun n => ?_
  simp only [gamma]
  rw [h.step, det_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_det_le_one (h.intB n))

lemma LatticeData.bddAbove (h : LatticeData A B c) : BddBelow (Set.range (gamma A)) :=
  ⟨c, by rintro _ ⟨n, rfl⟩; exact h.hdet n⟩

noncomputable def gammaLimit (A : ℕ → Matrix (Fin j) (Fin j) P) : ℝ := ⨅ n, gamma A n

lemma LatticeData.const_le_iInf (h : LatticeData A B c) : c ≤ gammaLimit A := le_ciInf fun n => h.hdet n

lemma LatticeData.iInf_pos (h : LatticeData A B c) : 0 < gammaLimit A := h.pos.trans_le h.const_le_iInf

lemma LatticeData.iInf_le (h : LatticeData A B c) (n : ℕ) : gammaLimit A ≤ gamma A n := ciInf_le h.bddAbove n

lemma LatticeData.inv_le_const (h : LatticeData A B c) (n : ℕ) (a b : Fin j) : ‖(A n)⁻¹ a b‖ ≤ c⁻¹ :=
  (norm_inv_le (h.intA n) a b).trans (inv_anti₀ h.pos (h.hdet n))

noncomputable def normSequence (A : ℕ → Matrix (Fin j) (Fin j) P) (x : Fin j → P) : ℝ :=
  ⨆ n, ‖x ᵥ* (A n)⁻¹‖

lemma LatticeData.bddAbove_of_bound (h : LatticeData A B c) (x : Fin j → P) :
    BddAbove (Set.range fun n => ‖x ᵥ* (A n)⁻¹‖) :=
  ⟨‖x‖ * c⁻¹, by
    rintro _ ⟨n, rfl⟩
    exact norm_vecMul_le x _ (inv_nonneg.2 h.pos.le) (h.inv_le_const n)⟩

lemma LatticeData.le_bound (h : LatticeData A B c) (x : Fin j → P) (n : ℕ) : ‖x ᵥ* (A n)⁻¹‖ ≤ normSequence A x :=
  le_ciSup (h.bddAbove_of_bound x) n

lemma LatticeData.bound_le (h : LatticeData A B c) (x : Fin j → P) {R : ℝ} (hR : ∀ n, ‖x ᵥ* (A n)⁻¹‖ ≤ R) :
    normSequence A x ≤ R :=
  ciSup_le hR

lemma LatticeData.isNorm (h : LatticeData A B c) : IsModuleNorm (normSequence A) where
  add x y := h.bound_le _ fun n => by
    rw [Matrix.add_vecMul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h.le_bound x n) (h.le_bound y n))
  smul a x := by
    simp only [normSequence, Matrix.smul_vecMul, norm_smul]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
  pos x hx := by
    have h1 : x = (x ᵥ* (A 0)⁻¹) ᵥ* A 0 := by
      rw [vecMul_vecMul, nonsing_inv_mul _ (h.isUnit 0), vecMul_one]
    have h2 : ‖x‖ ≤ ‖x ᵥ* (A 0)⁻¹‖ := by
      conv_lhs => rw [h1]
      exact vecMul_integral _ (h.intA 0)
    exact (norm_pos_iff.2 hx).trans_le (h2.trans (h.le_bound x 0))

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField
