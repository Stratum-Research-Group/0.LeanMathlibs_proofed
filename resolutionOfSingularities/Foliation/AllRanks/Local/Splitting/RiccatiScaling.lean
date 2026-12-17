import Foliation.AllRanks.Local.Splitting.AdaptedBasisBlocks

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem riccati_unscale (D : Derivation k Ω Ω) {d₁ d₂ : ℕ} (x : Ω) (hx : x ≠ 0)
    (G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω) (C : Matrix (Fin d₂) (Fin d₁) Ω) :
    (x • entrywiseDeriv D C + C * (x • G).toBlocks₁₁ - (x • G).toBlocks₂₂ * C = -(x • G).toBlocks₂₁ + C * (x • G).toBlocks₁₂ * C) ↔
    (entrywiseDeriv D C + C * G.toBlocks₁₁ - G.toBlocks₂₂ * C = -G.toBlocks₂₁ + C * G.toBlocks₁₂ * C) := by
  have e11 : (x • G).toBlocks₁₁ = x • G.toBlocks₁₁ := by ext; rfl
  have e12 : (x • G).toBlocks₁₂ = x • G.toBlocks₁₂ := by ext; rfl
  have e21 : (x • G).toBlocks₂₁ = x • G.toBlocks₂₁ := by ext; rfl
  have e22 : (x • G).toBlocks₂₂ = x • G.toBlocks₂₂ := by ext; rfl
  rw [e11, e12, e21, e22, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_sub,
    ← smul_neg, ← smul_add]
  exact (smul_right_injective _ hx).eq_iff

theorem riccati_unscale₁ (D : Derivation k Ω Ω) {d₁ d₂ : ℕ} (x : Ω) (hx : x ≠ 0)
    (G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω) (C : Matrix (Fin d₁) (Fin d₂) Ω) :
    (x • entrywiseDeriv D C + C * (x • G).toBlocks₂₂ - (x • G).toBlocks₁₁ * C = -(x • G).toBlocks₁₂ + C * (x • G).toBlocks₂₁ * C) ↔
    (entrywiseDeriv D C + C * G.toBlocks₂₂ - G.toBlocks₁₁ * C = -G.toBlocks₁₂ + C * G.toBlocks₂₁ * C) := by
  have e11 : (x • G).toBlocks₁₁ = x • G.toBlocks₁₁ := by ext; rfl
  have e12 : (x • G).toBlocks₁₂ = x • G.toBlocks₁₂ := by ext; rfl
  have e21 : (x • G).toBlocks₂₁ = x • G.toBlocks₂₁ := by ext; rfl
  have e22 : (x • G).toBlocks₂₂ = x • G.toBlocks₂₂ := by ext; rfl
  rw [e11, e12, e21, e22, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_sub,
    ← smul_neg, ← smul_add]
  exact (smul_right_injective _ hx).eq_iff

theorem fromRows_upperGraphRows_lowerGraphRows {d₁ d₂ : ℕ} (Cs : Matrix (Fin d₁) (Fin d₂) Ω) (C : Matrix (Fin d₂) (Fin d₁) Ω) :
    Matrix.fromRows (upperGraphRows Cs) (lowerGraphRows C) = Matrix.fromBlocks 1 Cs C 1 := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl

theorem upperGraphRows_mul {q d₁ d₂ : ℕ} (Cs : Matrix (Fin d₁) (Fin d₂) Ω) (E₁ : Matrix (Fin d₁) (Fin q) Ω)
    (E₂ : Matrix (Fin d₂) (Fin q) Ω) : upperGraphRows Cs * Matrix.fromRows E₁ E₂ = E₁ + Cs * E₂ := by
  rw [upperGraphRows, Matrix.fromCols_mul_fromRows, Matrix.one_mul]

theorem lowerGraphRows_mul {q d₁ d₂ : ℕ} (C : Matrix (Fin d₂) (Fin d₁) Ω) (E₁ : Matrix (Fin d₁) (Fin q) Ω)
    (E₂ : Matrix (Fin d₂) (Fin q) Ω) : lowerGraphRows C * Matrix.fromRows E₁ E₂ = C * E₁ + E₂ := by
  rw [lowerGraphRows, Matrix.fromCols_mul_fromRows, Matrix.one_mul]

theorem vecMul_mem_span_rows {d q : ℕ} (f : Matrix (Fin d) (Fin q) Ω) (c : Fin d → Ω) :
    c ᵥ* f ∈ Submodule.span Ω (Set.range f) :=
  vecMul_mem_of_rows_mem f (fun a => Submodule.subset_span (Set.mem_range_self a)) c

theorem gauge_one' (D : Derivation k Ω Ω) {q : ℕ} (G : Matrix (Fin q) (Fin q) Ω) :
    Statement.gaugeTransform D G (1 : Matrix (Fin q) (Fin q) Ω) = G := by
  rw [Statement.gaugeTransform, entrywiseDeriv_one', zero_add, Matrix.one_mul, inv_one, Matrix.mul_one]

end Foliation.AllRanks.Local.Splitting
