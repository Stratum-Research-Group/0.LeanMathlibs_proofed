import Foliation.AllRanks.Local.Splitting.NearIdentityDeterminant

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting

open Matrix Polynomial

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem exists_idempotent_of_isCoprimeResidue [CompleteSpace Ω] {q : ℕ} (A : Matrix (Fin q) (Fin q) Ω) (hA : Statement.IsIntegralMatrix A) (P₁ P₂ : Polynomial Ω)
    (hip1 : IsIntegralPoly P₁) (hip2 : IsIntegralPoly P₂) (hcop : IsCoprimeResidue P₁ P₂) (hcong : PolyResidueEq A.charpoly (P₁ * P₂)) :
    ∃ (Pi : Matrix (Fin q) (Fin q) Ω) (a b : Polynomial Ω), Statement.IsIntegralMatrix Pi ∧ Pi * Pi = Pi ∧ A * Pi = Pi * A ∧
      IsIntegralPoly a ∧ IsIntegralPoly b ∧ Statement.IsSmallMatrix (Pi * aeval A P₁) ∧ Statement.IsSmallMatrix ((1 - Pi) * aeval A P₂) ∧
      Statement.IsSmallMatrix ((1 - Pi) - aeval A P₁ * aeval A a) ∧ Statement.IsSmallMatrix (Pi - aeval A P₂ * aeval A b) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hcop
  have hχ : Statement.IsSmallMatrix (aeval A (P₁ * P₂)) := by
    have e : aeval A (P₁ * P₂) = aeval A (P₁ * P₂ - A.charpoly) := by
      rw [_root_.map_sub, Matrix.aeval_self_charpoly, sub_zero]
    rw [e]
    refine isSmallMatrix_aeval_of_coeff_small hA _ fun n => ?_
    have := hcong n
    rwa [← neg_sub, Polynomial.coeff_neg, norm_neg]
  have hR : Statement.IsSmallMatrix (aeval A (a * P₁ + b * P₂ - 1)) := isSmallMatrix_aeval_of_coeff_small hA _ hab
  have hia := isIntegralMatrix_aeval hA a ha
  have hib := isIntegralMatrix_aeval hA b hb
  have hi1 := isIntegralMatrix_aeval hA P₁ hip1
  have hi2 := isIntegralMatrix_aeval hA P₂ hip2
  set E₀ := aeval A (b * P₂) with hE₀
  have hE₀i : Statement.IsIntegralMatrix E₀ := isIntegralMatrix_aeval hA _ (isIntegralPoly_mul hb hip2)
  have hE₀N : Statement.IsSmallMatrix (E₀ * E₀ - E₀) := by
    have e : E₀ * E₀ - E₀ = aeval A (b * P₂ * (a * P₁ + b * P₂ - 1) - a * b * (P₁ * P₂)) := by
      rw [hE₀, ← _root_.map_mul, ← _root_.map_sub]; congr 1; ring
    rw [e, _root_.map_sub, _root_.map_mul (aeval A) (b * P₂) (a * P₁ + b * P₂ - 1), _root_.map_mul (aeval A) (a * b) (P₁ * P₂)]
    exact isSmallMatrix_sub (isIntegralMatrix_mul_isSmallMatrix hE₀i hR) (isIntegralMatrix_mul_isSmallMatrix (isIntegralMatrix_aeval hA _ (isIntegralPoly_mul ha hb)) hχ)
  obtain ⟨Pi, hPi, hPP, hPE, hcomm⟩ := exists_idempotent_lift E₀ hE₀i hE₀N
  have hAPi : A * Pi = Pi * A := hcomm A (mul_aeval_comm_self A _)
  have f1 : E₀ * aeval A P₁ = aeval A b * aeval A (P₁ * P₂) := by
    rw [hE₀, ← _root_.map_mul, ← _root_.map_mul]; congr 1; ring
  have f2 : (1 - E₀) * aeval A P₂ = aeval A a * aeval A (P₁ * P₂) - aeval A (a * P₁ + b * P₂ - 1) * aeval A P₂ := by
    have e1 : (1 : Matrix (Fin q) (Fin q) Ω) - E₀ = aeval A (1 - b * P₂) := by rw [_root_.map_sub, _root_.map_one]
    rw [e1, ← _root_.map_mul, ← _root_.map_mul, ← _root_.map_mul, ← _root_.map_sub]; congr 1; ring
  refine ⟨Pi, a, b, hPi, hPP, hAPi, ha, hb, ?_, ?_, ?_, ?_⟩
  · have e : Pi * aeval A P₁ = (Pi - E₀) * aeval A P₁ + E₀ * aeval A P₁ := by rw [Matrix.sub_mul]; abel
    rw [e, f1]
    exact isSmallMatrix_add (isSmallMatrix_mul_isIntegralMatrix hPE hi1) (isIntegralMatrix_mul_isSmallMatrix hib hχ)
  · have e : (1 - Pi) * aeval A P₂ = -((Pi - E₀) * aeval A P₂) + (1 - E₀) * aeval A P₂ := by
      simp only [Matrix.sub_mul]; abel
    rw [e, f2]
    exact isSmallMatrix_add (fun i j => by rw [Matrix.neg_apply, norm_neg]; exact isSmallMatrix_mul_isIntegralMatrix hPE hi2 i j)
      (isSmallMatrix_sub (isIntegralMatrix_mul_isSmallMatrix hia hχ) (isSmallMatrix_mul_isIntegralMatrix hR hi2))
  · have e : (1 - Pi) - aeval A P₁ * aeval A a = -(Pi - E₀) - aeval A (a * P₁ + b * P₂ - 1) := by
      have e2 : aeval A (a * P₁ + b * P₂ - 1) = aeval A P₁ * aeval A a + E₀ - 1 := by
        rw [_root_.map_sub, _root_.map_add, _root_.map_one, _root_.map_mul (aeval A) a P₁, hE₀, aeval_mul_aeval_comm A a P₁]
      rw [e2]; abel
    rw [e]
    exact isSmallMatrix_sub (fun i j => by rw [Matrix.neg_apply, norm_neg]; exact hPE i j) hR
  · have e : Pi - aeval A P₂ * aeval A b = Pi - E₀ := by rw [hE₀, ← _root_.map_mul, mul_comm]
    rw [e]; exact hPE

end Foliation.AllRanks.Local.Splitting
