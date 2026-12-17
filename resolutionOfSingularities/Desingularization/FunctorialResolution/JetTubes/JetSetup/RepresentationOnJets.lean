import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameMatrices
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {D : Type u} [CommRing D] [Algebra k D]

theorem representation_mulVec_jetEval (σ : powerSubalgebra k Q.baseIdeal q →ₐ[k] D) (hσ : IsUnit (σ S.f)) (g₀ g₁ Du : GL (Fin S.jetData.rank) D) (u v l : Dˣ)
    (hDu : (Du : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) D) = Matrix.diagonal fun i => (u : D) ^ (S.jetData.degree i).2) :
    (representationEval S.ρ g₀ u v).mulVec (fun i => (l : D) * invariantEval S.κ S.N σ g₁ i) =
      fun i => ((l * v * (u ^ S.n₀)⁻¹ : Dˣ) : D) * invariantEval S.κ S.N σ (Du * (g₁ * g₀⁻¹)) i := by
  have hQ := S.quotient
  have hE1 := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hE2 := hQ.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hmul, hone, -⟩ := hQ.2.2.1 D
  have hsplit : representationEval S.ρ g₀ u v =
      (v : D) • (representationEval S.ρ 1 u 1 * representationEval S.ρ g₀ 1 1) := by
    have a := hmul 1 g₀ u 1 1 1
    have b := hmul 1 g₀ 1 u v 1
    simp only [one_mul, mul_one] at a b
    rw [b, hone, a, smul_mul_assoc, one_mul]
  have h2 := hE2 D σ (g₁ * g₀⁻¹) (Du * (g₁ * g₀⁻¹)) u hσ (by rw [Units.val_mul, hDu])
  have hl : (fun i => (l : D) * invariantEval S.κ S.N σ g₁ i) = (l : D) • invariantEval S.κ S.N σ g₁ := by
    funext i; simp [smul_eq_mul]
  have hsm : ∀ (c : D) (M : Matrix (Fin S.L) (Fin S.L) D) (x : Fin S.L → D), (c • M).mulVec x = c • M.mulVec x := by
    intro c M x
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [h2, hsplit, hl, hE1 D σ g₁ g₀ hσ, Matrix.mulVec_smul, hsm, Matrix.mulVec_mulVec]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have hu : ((((u ^ S.n₀)⁻¹ : Dˣ)) : D) * ((u ^ S.n₀ : Dˣ) : D) = 1 := Units.inv_mul _
  generalize ((representationEval S.ρ 1 u 1 * representationEval S.ρ g₀ 1 1).mulVec (invariantEval S.κ S.N σ g₁) i) = X
  simp only [Units.val_mul]
  linear_combination (-((l : D) * (v : D) * X)) * hu

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
