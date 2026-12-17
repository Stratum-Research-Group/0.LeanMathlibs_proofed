import Desingularization.LogResolution.UniformizationStates.WeightedValue

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {R : Type*} [CommRing R] [Algebra k R]

theorem twistedDerivation_map_one (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) : E 1 = 0 := by
  have := hE 1 1; simp only [mul_one, map_one, one_mul] at this
  have h2 : E 1 + E 1 = E 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

def twistedDerivationKernel (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) : Subalgebra k K where
  carrier := {x | E x = 0}
  mul_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) => show E (a * b) = 0 by
    rw [hE, ha, hb]; ring
  add_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) => show E (a + b) = 0 by
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => show E (algebraMap k K c) = 0 by
    rw [Algebra.algebraMap_eq_smul_one, E.map_smul, twistedDerivation_map_one Φ Ψ E hE, smul_zero]

theorem twistedDerivation_eq_zero_on_adjoin [Nontrivial R] (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) {ι : Type*} (τ : ι → K)
    (hτ : ∀ i, E (τ i) = 0) : ∀ x ∈ IntermediateField.adjoin k (Set.range τ), E x = 0 := by
  let Z := (twistedDerivationKernel Φ Ψ E hE).toIntermediateField (fun x (hx : E x = 0) => by
    show E x⁻¹ = 0
    by_cases hx0 : x = 0
    · simp [hx0]
    have := hE x x⁻¹
    rw [mul_inv_cancel₀ hx0, twistedDerivation_map_one Φ Ψ E hE, hx, zero_mul, add_zero] at this
    exact ((IsUnit.mk0 x hx0).map Φ).mul_right_eq_zero.1 this.symm)
  have hle : IntermediateField.adjoin k (Set.range τ) ≤ Z :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hτ i)
  exact fun x hx => hle hx

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap
