import Mathlib
namespace Desingularization.FunctorialResolution.JetTubes.GroupoidPoints

open Matrix

theorem vecMul_congr_mod {O : Type*} [CommRing O] {r : ℕ} (I : Ideal O) (x₁ x₂ w y₂ d : Fin r → O)
    (g₀ g₁ g₂ g₂' Du : GL (Fin r) O) (hy₂ : y₂ = vecMul x₂ ((g₂⁻¹ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O))
    (hDu : ((Du⁻¹ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) = diagonal d)
    (h1 : ∀ j, vecMul x₁ ((g₁⁻¹ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) j - w j ∈ I)
    (h2 : ∀ j, x₂ j - vecMul x₁ ((g₀⁻¹ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) j ∈ I)
    (h3 : ∀ i j, (g₂' : Matrix (Fin r) (Fin r) O) i j - (g₂ : Matrix (Fin r) (Fin r) O) i j ∈ I) :
    ∀ l, d l * w l - ∑ s, ((g₂' * (Du * (g₁ * g₀⁻¹))⁻¹ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) s l * y₂ s ∈ I := by
  intro l
  set f : O →+* O ⧸ I := Ideal.Quotient.mk I with hf
  set F : GL (Fin r) O →* GL (Fin r) (O ⧸ I) := Matrix.GeneralLinearGroup.map f with hF
  have hcoe : ∀ g : GL (Fin r) O, ((F g : GL (Fin r) (O ⧸ I)) : Matrix (Fin r) (Fin r) (O ⧸ I))
      = (g : Matrix (Fin r) (Fin r) O).map f := fun g => rfl
  have hv : ∀ (v : Fin r → O) (g : GL (Fin r) O),
      f ∘ vecMul v (g : Matrix (Fin r) (Fin r) O)
        = vecMul (f ∘ v) (F g : Matrix (Fin r) (Fin r) (O ⧸ I)) := by
    intro v g; funext j; rw [hcoe]; exact RingHom.map_vecMul f _ v j
  have E1 : vecMul (f ∘ x₁) (F g₁⁻¹ : Matrix (Fin r) (Fin r) (O ⧸ I)) = f ∘ w := by
    rw [← hv]; funext j; exact Ideal.Quotient.eq.mpr (h1 j)
  have E2 : f ∘ x₂ = vecMul (f ∘ x₁) (F g₀⁻¹ : Matrix (Fin r) (Fin r) (O ⧸ I)) := by
    rw [← hv]; funext j; exact Ideal.Quotient.eq.mpr (h2 j)
  have E3 : F g₂' = F g₂ := by
    ext i j; rw [hcoe, hcoe]; exact Ideal.Quotient.eq.mpr (h3 i j)
  have Ey : f ∘ y₂ = vecMul (f ∘ x₂) (F g₂⁻¹ : Matrix (Fin r) (Fin r) (O ⧸ I)) := by
    rw [hy₂, hv]
  have ED : (F Du⁻¹ : Matrix (Fin r) (Fin r) (O ⧸ I)) = diagonal (f ∘ d) := by
    rw [hcoe, hDu]; ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
  have hsum : ∑ s, ((g₂' * (Du * (g₁ * g₀⁻¹))⁻¹ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) s l * y₂ s
      = vecMul y₂ ((g₂' * (Du * (g₁ * g₀⁻¹))⁻¹ : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) l := by
    simp only [vecMul, dotProduct, mul_comm]
  have hM : ((F g₀⁻¹ : GL (Fin r) (O ⧸ I)) : Matrix (Fin r) (Fin r) (O ⧸ I))
        * (F g₂⁻¹ : Matrix (Fin r) (Fin r) (O ⧸ I))
        * (F (g₂' * (Du * (g₁ * g₀⁻¹))⁻¹) : Matrix (Fin r) (Fin r) (O ⧸ I))
      = (F g₁⁻¹ : Matrix (Fin r) (Fin r) (O ⧸ I)) * (F Du⁻¹ : Matrix (Fin r) (Fin r) (O ⧸ I)) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [map_mul, map_inv, E3]
    group
  apply Ideal.Quotient.eq.mp
  show f (d l * w l) = f _
  rw [hsum]
  have key := congrFun (hv y₂ (g₂' * (Du * (g₁ * g₀⁻¹))⁻¹)) l
  simp only [Function.comp_apply] at key
  rw [key, Ey, E2, vecMul_vecMul, vecMul_vecMul, ← mul_assoc, hM, ← vecMul_vecMul, E1, ED, vecMul_diagonal]
  simp only [Function.comp_apply, map_mul]
  exact mul_comm _ _

end Desingularization.FunctorialResolution.JetTubes.GroupoidPoints
