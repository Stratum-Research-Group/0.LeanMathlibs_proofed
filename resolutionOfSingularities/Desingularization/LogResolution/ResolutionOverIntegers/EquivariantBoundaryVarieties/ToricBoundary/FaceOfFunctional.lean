import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitsAndSpan
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

def faceOfFunctional (Q : AddSubmonoid (Fin r → ℤ)) (φ : (Fin r → ℤ) →+ ℤ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | a ∈ Q ∧ φ a = 0}
  zero_mem' := ⟨Q.zero_mem, map_zero φ⟩
  add_mem' ha hb := ⟨Q.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩

theorem faceOfFunctional_le (φ : (Fin r → ℤ) →+ ℤ) : faceOfFunctional Q φ ≤ Q := fun _ h => h.1

theorem mem_faceOfFunctional_of_add_mem {φ : (Fin r → ℤ) →+ ℤ} (hφ : ∀ a ∈ Q, 0 ≤ φ a) :
    ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ faceOfFunctional Q φ → a ∈ faceOfFunctional Q φ := by
  intro a ha b hb h
  refine ⟨ha, ?_⟩
  have h2 : φ (a + b) = 0 := h.2
  rw [map_add] at h2
  have h3 := hφ a ha
  have h4 := hφ b hb
  omega

def faceComplementMonomials (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (φ : (Fin r → ℤ) →+ ℤ) : Set K :=
  {f | ∃ a ∈ Q, a ∉ faceOfFunctional Q φ ∧ f = unitMonomial e a}

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
