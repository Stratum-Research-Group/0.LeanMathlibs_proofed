import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

section
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_pMonomial_mul_pow_eq_sum_vecMul (τ t₀ : ι → R) (E : Matrix (ι → Fin p) (ι → Fin p) R)
    (h : ∀ J, pMonomial p t₀ J = ∑ I, pMonomial p τ I * E J I ^ p) (b : (ι → Fin p) → R) :
    ∑ J, pMonomial p t₀ J * b J ^ p = ∑ I, pMonomial p τ I * (Matrix.vecMul b E I) ^ p := by
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Matrix.vecMul, dotProduct, sum_pow_char, Finset.mul_sum, mul_pow]
  refine Finset.sum_congr rfl fun J _ => ?_
  ring

end

theorem isPBasisOfUnitTransitionMatrix {p : ℕ} [Fact p.Prime] : IsPBasisOfUnitTransitionMatrix.{u} p := by
  unfold IsPBasisOfUnitTransitionMatrix
  intro R _ _ ι _ _ τ t₀ E hτ h hE f
  obtain ⟨a, ha, -⟩ := hτ f
  have hinv : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hE
  · refine ⟨Matrix.vecMul a E⁻¹, ?_, ?_⟩
    · simp only
      rw [sum_pMonomial_mul_pow_eq_sum_vecMul τ t₀ E h, Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one, ha]
    · intro b hb
      have h2 : f = ∑ I, pMonomial p τ I * (Matrix.vecMul b E I) ^ p := by rw [hb, sum_pMonomial_mul_pow_eq_sum_vecMul τ t₀ E h]
      have h3 := (hτ f).unique h2 (by rw [ha])
      have h4 : Matrix.vecMul (Matrix.vecMul b E) E⁻¹ = Matrix.vecMul a E⁻¹ := by rw [h3]
      rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv E hE, Matrix.vecMul_one] at h4

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
