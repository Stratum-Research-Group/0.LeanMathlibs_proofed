import Foliation.AllRanks.Local.Splitting.SplittingIdempotent

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting

open Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem fromCols_add_fromCols' {m n₁ n₂ : Type} (A₁ B₁ : Matrix m n₁ Ω) (A₂ B₂ : Matrix m n₂ Ω) :
    Matrix.fromCols A₁ A₂ + Matrix.fromCols B₁ B₂ = Matrix.fromCols (A₁ + B₁) (A₂ + B₂) := by
  ext i j; rcases j with j | j <;> rfl

theorem entrywiseDeriv_fromCols (D : Derivation k Ω Ω) {m n₁ n₂ : Type} (A₁ : Matrix m n₁ Ω) (A₂ : Matrix m n₂ Ω) :
    Statement.entrywiseDeriv D (Matrix.fromCols A₁ A₂) = Matrix.fromCols (Statement.entrywiseDeriv D A₁) (Statement.entrywiseDeriv D A₂) := by
  ext i j; rcases j with j | j <;> rfl

theorem entrywiseDeriv_one' (D : Derivation k Ω Ω) {n : Type} [DecidableEq n] : Statement.entrywiseDeriv D (1 : Matrix n n Ω) = 0 := by
  ext i j; simp only [Statement.entrywiseDeriv, Matrix.one_apply, Matrix.zero_apply]; split_ifs <;> simp

def lowerGraphRows {d₁ d₂ : ℕ} (C : Matrix (Fin d₂) (Fin d₁) Ω) : Matrix (Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω :=
  Matrix.fromCols C (1 : Matrix (Fin d₂) (Fin d₂) Ω)

theorem riccati_iff_lowerGraphRows_stable (D : Derivation k Ω Ω) {d₁ d₂ : ℕ} (G' : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (C : Matrix (Fin d₂) (Fin d₁) Ω) :
    (∃ Z : Matrix (Fin d₂) (Fin d₂) Ω, Statement.entrywiseDeriv D (lowerGraphRows C) + lowerGraphRows C * G' = Z * lowerGraphRows C) ↔
    Statement.entrywiseDeriv D C + C * G'.toBlocks₁₁ - G'.toBlocks₂₂ * C = -G'.toBlocks₂₁ + C * G'.toBlocks₁₂ * C := by
  have hG : G' = Matrix.fromBlocks G'.toBlocks₁₁ G'.toBlocks₁₂ G'.toBlocks₂₁ G'.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks G').symm
  constructor
  · rintro ⟨Z, hZ⟩
    rw [lowerGraphRows, hG, entrywiseDeriv_fromCols, entrywiseDeriv_one', Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols,
      fromCols_add_fromCols'] at hZ
    have h1 := congrArg Matrix.toCols₁ hZ
    have h2 := congrArg Matrix.toCols₂ hZ
    simp only [Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols, Matrix.one_mul, Matrix.mul_one, zero_add] at h1 h2
    have h3 : Statement.entrywiseDeriv D C + C * G'.toBlocks₁₁ + G'.toBlocks₂₁ = C * G'.toBlocks₁₂ * C + G'.toBlocks₂₂ * C := by
      rw [add_assoc, h1, ← h2, Matrix.add_mul]
    rw [← sub_eq_zero]
    rw [show Statement.entrywiseDeriv D C + C * G'.toBlocks₁₁ - G'.toBlocks₂₂ * C - (-G'.toBlocks₂₁ + C * G'.toBlocks₁₂ * C) =
      (Statement.entrywiseDeriv D C + C * G'.toBlocks₁₁ + G'.toBlocks₂₁) - (C * G'.toBlocks₁₂ * C + G'.toBlocks₂₂ * C) by abel,
      h3, sub_self]
  · intro h
    refine ⟨C * G'.toBlocks₁₂ + G'.toBlocks₂₂, ?_⟩
    conv_lhs => rw [lowerGraphRows, hG]
    rw [lowerGraphRows, entrywiseDeriv_fromCols, entrywiseDeriv_one', Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, fromCols_add_fromCols']
    simp only [Matrix.one_mul, Matrix.mul_one, zero_add]
    congr 1
    rw [Matrix.add_mul, ← sub_eq_zero]
    rw [show Statement.entrywiseDeriv D C + (C * G'.toBlocks₁₁ + G'.toBlocks₂₁) - (C * G'.toBlocks₁₂ * C + G'.toBlocks₂₂ * C) =
      (Statement.entrywiseDeriv D C + C * G'.toBlocks₁₁ - G'.toBlocks₂₂ * C) - (-G'.toBlocks₂₁ + C * G'.toBlocks₁₂ * C) by abel,
      h, sub_self]

def upperGraphRows {d₁ d₂ : ℕ} (C : Matrix (Fin d₁) (Fin d₂) Ω) : Matrix (Fin d₁) (Fin d₁ ⊕ Fin d₂) Ω :=
  Matrix.fromCols (1 : Matrix (Fin d₁) (Fin d₁) Ω) C

theorem riccati_iff_upperGraphRows_stable (D : Derivation k Ω Ω) {d₁ d₂ : ℕ} (G' : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (C : Matrix (Fin d₁) (Fin d₂) Ω) :
    (∃ Z : Matrix (Fin d₁) (Fin d₁) Ω, Statement.entrywiseDeriv D (upperGraphRows C) + upperGraphRows C * G' = Z * upperGraphRows C) ↔
    Statement.entrywiseDeriv D C + C * G'.toBlocks₂₂ - G'.toBlocks₁₁ * C = -G'.toBlocks₁₂ + C * G'.toBlocks₂₁ * C := by
  have hG : G' = Matrix.fromBlocks G'.toBlocks₁₁ G'.toBlocks₁₂ G'.toBlocks₂₁ G'.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks G').symm
  constructor
  · rintro ⟨Z, hZ⟩
    rw [upperGraphRows, hG, entrywiseDeriv_fromCols, entrywiseDeriv_one', Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols,
      fromCols_add_fromCols'] at hZ
    have h1 := congrArg Matrix.toCols₁ hZ
    have h2 := congrArg Matrix.toCols₂ hZ
    simp only [Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols, Matrix.one_mul, Matrix.mul_one, zero_add] at h1 h2
    have h3 : Statement.entrywiseDeriv D C + C * G'.toBlocks₂₂ + G'.toBlocks₁₂ = C * G'.toBlocks₂₁ * C + G'.toBlocks₁₁ * C := by
      rw [← h1] at h2
      rw [add_assoc, add_comm (C * G'.toBlocks₂₂), h2, Matrix.add_mul]; abel
    rw [← sub_eq_zero]
    rw [show Statement.entrywiseDeriv D C + C * G'.toBlocks₂₂ - G'.toBlocks₁₁ * C - (-G'.toBlocks₁₂ + C * G'.toBlocks₂₁ * C) =
      (Statement.entrywiseDeriv D C + C * G'.toBlocks₂₂ + G'.toBlocks₁₂) - (C * G'.toBlocks₂₁ * C + G'.toBlocks₁₁ * C) by abel,
      h3, sub_self]
  · intro h
    refine ⟨G'.toBlocks₁₁ + C * G'.toBlocks₂₁, ?_⟩
    conv_lhs => rw [upperGraphRows, hG]
    rw [upperGraphRows, entrywiseDeriv_fromCols, entrywiseDeriv_one', Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, fromCols_add_fromCols']
    simp only [Matrix.one_mul, Matrix.mul_one, zero_add]
    congr 1
    rw [Matrix.add_mul, ← sub_eq_zero]
    rw [show Statement.entrywiseDeriv D C + (G'.toBlocks₁₂ + C * G'.toBlocks₂₂) - (G'.toBlocks₁₁ * C + C * G'.toBlocks₂₁ * C) =
      (Statement.entrywiseDeriv D C + C * G'.toBlocks₂₂ - G'.toBlocks₁₁ * C) - (-G'.toBlocks₁₂ + C * G'.toBlocks₂₁ * C) by abel,
      h, sub_self]

theorem nablaVec_row_eq' (D : Derivation k Ω Ω) {m : Type} {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω)
    (P : Matrix m (Fin q) Ω) (i : m) : nablaVec D B (P i) = (Statement.entrywiseDeriv D P + P * B) i := by
  ext j; simp [nablaVec, Statement.entrywiseDeriv, Matrix.vecMul, Matrix.mul_apply, dotProduct]

theorem span_rows_stable_iff_exists (D : Derivation k Ω Ω) {q : ℕ} (G : Matrix (Fin q) (Fin q) Ω) {ι : Type} [Fintype ι]
    [DecidableEq ι] (R : Matrix ι (Fin q) Ω) (Rinv : Matrix (Fin q) ι Ω) (hRR : Rinv * R = 1) (hRR' : R * Rinv = 1)
    {d : ℕ} (W : Matrix (Fin d) ι Ω) :
    IsNablaStable D G (Submodule.span Ω (Set.range (W * R))) ↔ ∃ Z : Matrix (Fin d) (Fin d) Ω,
      Statement.entrywiseDeriv D W + W * gaugeTransform D G R Rinv = Z * W := by
  have key : Statement.entrywiseDeriv D (W * R) + W * R * G = (Statement.entrywiseDeriv D W + W * gaugeTransform D G R Rinv) * R := by
    rw [entrywiseDeriv_mul_rect, Matrix.add_mul, Matrix.mul_assoc W (gaugeTransform D G R Rinv) R, gaugeTransform_mul D G R Rinv hRR,
      Matrix.mul_add, Matrix.mul_assoc, add_assoc]
  constructor
  · intro hst
    have hrow : ∀ b, ∃ z : Fin d → Ω, ∑ b', z b' • (W * R) b' = nablaVec D G ((W * R) b) := fun b =>
      (Submodule.mem_span_range_iff_exists_fun Ω).1 (hst _ (Submodule.subset_span ⟨b, rfl⟩))
    choose z hz using hrow
    refine ⟨Matrix.of z, ?_⟩
    have h2 : (Statement.entrywiseDeriv D W + W * gaugeTransform D G R Rinv) * R = Matrix.of z * W * R := by
      rw [← key]
      ext b j
      have := congrFun (hz b) j
      rw [nablaVec_row_eq'] at this
      rw [← this, Matrix.mul_assoc, Matrix.mul_apply]
      simp [Finset.sum_apply]
    calc Statement.entrywiseDeriv D W + W * gaugeTransform D G R Rinv = (Statement.entrywiseDeriv D W + W * gaugeTransform D G R Rinv) * R * Rinv := by
          rw [Matrix.mul_assoc, hRR', Matrix.mul_one]
      _ = Matrix.of z * W := by rw [h2, Matrix.mul_assoc, hRR', Matrix.mul_one]
  · rintro ⟨Z, hZ⟩
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [nablaVec_row_eq', key, hZ, Matrix.mul_assoc]
      have e : (Z * (W * R)) b = ∑ b', Z b b' • (W * R) b' := by
        ext j; simp [Matrix.mul_apply, Finset.sum_apply]
      rw [e]
      exact Submodule.sum_mem _ fun b' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b', rfl⟩)
    | zero => have : nablaVec D G 0 = 0 := by ext j; simp [nablaVec]
              rw [this]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [nablaVec_add]; exact Submodule.add_mem _ hx hy
    | smul c x hxm hx =>
      rw [nablaVec_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxm) (Submodule.smul_mem _ _ hx)

end Foliation.AllRanks.Local.Splitting
