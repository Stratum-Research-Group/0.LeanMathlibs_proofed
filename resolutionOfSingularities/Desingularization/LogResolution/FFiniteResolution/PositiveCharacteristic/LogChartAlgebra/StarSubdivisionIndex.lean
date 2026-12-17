import Mathlib
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

def rationalDual {C : Type} [Fintype C] (Λ : AddSubgroup (C → ℤ)) : Set (C → ℚ) :=
  {w | ∀ l ∈ Λ, ∃ z : ℤ, ∑ j, w j * (l j : ℚ) = z}

def IsImageLattice {C C' : Type} [Fintype C] (Λ : AddSubgroup (C → ℤ)) (Φ : C' → C → ℚ) (Λ' : AddSubgroup (C' → ℤ)) :
    Prop :=
  ∀ μ : C' → ℤ, μ ∈ Λ' ↔ ∃ l ∈ Λ, ∀ ξ, (μ ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ)

def IsStarSubdivisionCone {C C' : Type} [Fintype C] [DecidableEq C] (Φ : C' → C → ℚ) (o : C') (g : C' → C) (v : C → ℚ) :
    Prop :=
  Φ o = v ∧ (∀ ξ, ξ ≠ o → Φ ξ = Pi.single (g ξ) 1) ∧ (∀ ξ ξ', ξ ≠ o → ξ' ≠ o → g ξ = g ξ' → ξ = ξ') ∧
  (∀ j, 0 ≤ v j)

def ExistsNonzeroDualPointInUnitBox : Prop := ∀ (C : Type) [Fintype C] (Λ : AddSubgroup (C → ℤ)), Λ.FiniteIndex → Λ ≠ ⊤ →
  ∃ w ∈ rationalDual Λ, w ≠ 0 ∧ ∀ j, 0 ≤ w j ∧ w j < 1

def StarSubdivisionIndexLT : Prop := ∀ (C C' : Type) [Fintype C] [DecidableEq C] [Fintype C'] (Λ : AddSubgroup (C → ℤ))
    (Λ' : AddSubgroup (C' → ℤ)) (Φ : C' → C → ℚ) (o : C') (g : C' → C) (v : C → ℚ) (i : C),
  Λ.FiniteIndex → IsImageLattice Λ Φ Λ' → IsStarSubdivisionCone Φ o g v → v ∈ rationalDual Λ → (∀ j, v j < 1) → 0 < v i → (∀ ξ, ξ ≠ o → g ξ ≠ i) →
  Λ'.FiniteIndex ∧ Λ'.index < Λ.index

def StarSubdivisionFiniteIndexIff : Prop := ∀ (C C' : Type) [Fintype C] [DecidableEq C] [Fintype C'] (Λ : AddSubgroup (C → ℤ))
    (Λ' : AddSubgroup (C' → ℤ)) (Φ : C' → C → ℚ) (o : C') (Λ₀ : AddSubgroup ({ξ // ξ ≠ o} → ℤ))
    (g : C' → C) (v : C → ℚ),
  IsImageLattice Λ Φ Λ' → IsStarSubdivisionCone Φ o g v → IsImageLattice Λ (fun ξ => Φ ξ.1) Λ₀ →
  (∃ l ∈ Λ, (∀ ξ, ξ ≠ o → l (g ξ) = 0) ∧ ∑ j, v j * (l j : ℚ) ≠ 0) →
  (Λ'.FiniteIndex ↔ Λ₀.FiniteIndex)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
