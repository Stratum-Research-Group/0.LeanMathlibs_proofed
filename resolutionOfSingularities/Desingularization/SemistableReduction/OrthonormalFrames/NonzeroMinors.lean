import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
open scoped NNReal

namespace Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
open Matrix

variable {𝕜 : Type*} [NormedField 𝕜]

def HasNonzeroMinor {D N : ℕ} (B : Matrix (Fin D) (Fin N) 𝕜) (n : ℕ) : Prop :=
  ∃ (ρ : Fin n → Fin D) (σ : Fin n → Fin N), (B.submatrix ρ σ).det ≠ 0

lemma hasNonzeroMinor_zero {D N : ℕ} (B : Matrix (Fin D) (Fin N) 𝕜) : HasNonzeroMinor B 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp⟩

lemma not_hasNonzeroMinor_of_lt {D N : ℕ} (B : Matrix (Fin D) (Fin N) 𝕜) {n : ℕ} (hn : D < n) :
    ¬ HasNonzeroMinor B n := by
  rintro ⟨ρ, σ, h⟩
  have : ¬ Function.Injective ρ := fun hi => by
    have := Fintype.card_le_of_injective ρ hi
    simp at this; omega
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 this
  exact h (Matrix.det_zero_of_row_eq hne (by ext c; simp [hab]))

lemma updateCol_submatrix_eq_submatrix_update {D N d : ℕ} (B : Matrix (Fin D) (Fin N) 𝕜) (ρ : Fin d → Fin D)
    (σ : Fin d → Fin N) (i : Fin d) (k : Fin N) :
    (B.submatrix ρ σ).updateCol i (fun j => B (ρ j) k) = B.submatrix ρ (Function.update σ i k) := by
  ext a b
  by_cases h : b = i
  · subst h; simp
  · simp [h]

lemma inv_mulVec_apply_eq_det_updateCol {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) (b : Fin d → 𝕜) (i : Fin d) :
    (A⁻¹ *ᵥ b) i = (A.det)⁻¹ * (A.updateCol i b).det := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
    Matrix.cramer_apply, Ring.inverse_eq_inv', smul_eq_mul]

lemma exists_not_hasNonzeroMinor_succ {D N : ℕ} (B : Matrix (Fin D) (Fin N) 𝕜) : ∃ n, ¬ HasNonzeroMinor B (n + 1) :=
  ⟨D, not_hasNonzeroMinor_of_lt B (by omega)⟩

lemma exists_max_hasNonzeroMinor {D N : ℕ} (B : Matrix (Fin D) (Fin N) 𝕜) :
    ∃ d, HasNonzeroMinor B d ∧ ¬ HasNonzeroMinor B (d + 1) := by
  classical
  refine ⟨Nat.find (exists_not_hasNonzeroMinor_succ B), ?_, Nat.find_spec (exists_not_hasNonzeroMinor_succ B)⟩
  rcases h : Nat.find (exists_not_hasNonzeroMinor_succ B) with _ | d
  · exact hasNonzeroMinor_zero B
  · have := Nat.find_min (exists_not_hasNonzeroMinor_succ B) (m := d) (by omega)
    simpa using this

lemma det_fromBlocks_eq_zero_of_not_hasNonzeroMinor {D N d : ℕ} (B : Matrix (Fin D) (Fin N) 𝕜) (hB : ¬ HasNonzeroMinor B (d + 1))
    (ρ : Fin d → Fin D) (σ : Fin d → Fin N) (r : Fin D) (k : Fin N) :
    (Matrix.fromBlocks (B.submatrix ρ σ) (Matrix.of fun (i : Fin d) (_ : Fin 1) => B (ρ i) k)
      (Matrix.of fun (_ : Fin 1) (i : Fin d) => B r (σ i))
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => B r k)).det = 0 := by
  let e : Fin d ⊕ Fin 1 ≃ Fin (d + 1) := finSumFinEquiv
  let ρ' : Fin (d + 1) → Fin D := fun a => Sum.elim ρ (fun _ => r) (e.symm a)
  let σ' : Fin (d + 1) → Fin N := fun a => Sum.elim σ (fun _ => k) (e.symm a)
  have h0 : (B.submatrix ρ' σ').det = 0 := by
    by_contra h; exact hB ⟨ρ', σ', h⟩
  rw [← Matrix.det_submatrix_equiv_self e] at h0
  convert h0 using 2
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [ρ', σ']

theorem exists_mul_orthonormal_rows_span {D N : ℕ} (B : Matrix (Fin D) (Fin N) 𝕜) :
    ∃ (d : ℕ) (T : Matrix (Fin d) (Fin D) 𝕜) (σ : Fin d → Fin N),
      (∀ i l, (T * B) i (σ l) = if i = l then 1 else 0) ∧ (∀ i k, ‖(T * B) i k‖ ≤ 1) ∧
      B = B.submatrix id σ * (T * B) := by
  classical
  obtain ⟨d, hd, hd1⟩ := exists_max_hasNonzeroMinor B
  obtain ⟨ρ0, σ0, h0⟩ := hd
  haveI : Nonempty ((Fin d → Fin D) × (Fin d → Fin N)) := ⟨(ρ0, σ0)⟩
  obtain ⟨⟨ρ, σ⟩, hmax⟩ := Finite.exists_max
    (fun x : (Fin d → Fin D) × (Fin d → Fin N) => ‖(B.submatrix x.1 x.2).det‖)
  have hA : (B.submatrix ρ σ).det ≠ 0 := by
    intro h; have := hmax (ρ0, σ0); simp only [h, norm_zero] at this
    exact h0 (norm_le_zero_iff.1 this)
  set A := B.submatrix ρ σ with hAdef
  let S : Matrix (Fin d) (Fin D) 𝕜 := Matrix.of fun i r => if r = ρ i then 1 else 0
  have hSB : S * B = B.submatrix ρ id := by ext i k; simp [S, Matrix.mul_apply]
  refine ⟨d, A⁻¹ * S, σ, ?_, ?_, ?_⟩
  · intro i l
    rw [Matrix.mul_assoc, hSB]
    have : (A⁻¹ * B.submatrix ρ id) i (σ l) = (A⁻¹ * A) i l := by simp [Matrix.mul_apply, A]
    rw [this, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), Matrix.one_apply]
  · intro i k
    rw [Matrix.mul_assoc, hSB]
    have : (A⁻¹ * B.submatrix ρ id) i k = (A⁻¹ *ᵥ fun j => B (ρ j) k) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this, inv_mulVec_apply_eq_det_updateCol, hAdef, updateCol_submatrix_eq_submatrix_update, norm_mul, norm_inv]
    have h2 := hmax (ρ, Function.update σ i k)
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hA), mul_one]; exact h2
  · ext r k
    have h := det_fromBlocks_eq_zero_of_not_hasNonzeroMinor B hd1 ρ σ r k
    haveI := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hA)
    rw [Matrix.det_fromBlocks₁₁, Matrix.det_fin_one] at h
    have h' := (mul_eq_zero.1 h).resolve_left hA
    rw [Matrix.invOf_eq_nonsing_inv, Matrix.sub_apply, sub_eq_zero] at h'
    rw [Matrix.mul_assoc, hSB, ← Matrix.mul_assoc]
    simpa [Matrix.mul_apply] using h'

end Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
