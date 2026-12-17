import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.PolydiscSubstitutions.RelativePBasis
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
open IntermediateField Desingularization.LogResolution.FiberSystems

section
variable {M : Type u} [Field M]

variable {k : Type u} [Field k] [Algebra k M]

lemma isRelativePBasis_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (B : IntermediateField k M) {z : ι → M} (e : ι' ≃ ι)
    (h : IsRelativePBasis B z) : IsRelativePBasis B (z ∘ ⇑e) :=
  Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isRelativePBasis_comp_equiv B e h

end

section
variable {k M R : Type*} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]

lemma algHom_eq_of_mem_adjoin (φ₁ φ₂ : M →ₐ[k] R) (S : Set M) (h : ∀ x ∈ S, φ₁ x = φ₂ x) :
    ∀ x ∈ adjoin k S, φ₁ x = φ₂ x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · simp [h0]
    · have e1 : φ₁ x * φ₁ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      have e2 : φ₂ x * φ₂ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      have e3 : φ₂ x⁻¹ * φ₂ x = 1 := by rw [mul_comm]; exact e2
      calc φ₁ x⁻¹ = (φ₂ x⁻¹ * φ₂ x) * φ₁ x⁻¹ := by rw [e3, one_mul]
        _ = φ₂ x⁻¹ * (φ₁ x * φ₁ x⁻¹) := by rw [hx]; ring
        _ = φ₂ x⁻¹ := by rw [e1, mul_one]

end

end Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
