import Desingularization.WeakFactorization.RegularSchemesAndFans
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

def toRatVec {d : ℕ} (v : Fin d → ℤ) : Fin d → ℚ := fun i => (v i : ℚ)

def IsPrimitive {d : ℕ} (v : Fin d → ℤ) : Prop := Finset.univ.gcd v = 1

structure SimplicialFan (d : ℕ) where
  cones : Finset (Finset (Fin d → ℤ))
  subset_mem : ∀ σ ∈ cones, ∀ τ ⊆ σ, τ ∈ cones
  linearIndependent : ∀ σ ∈ cones, LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ))
  isPrimitive : ∀ σ ∈ cones, ∀ v ∈ σ, IsPrimitive v
  cone_inter : ∀ σ ∈ cones, ∀ τ ∈ cones, rationalCone σ ∩ rationalCone τ = rationalCone (σ ∩ τ)

def SimplicialFan.support {d : ℕ} (S : SimplicialFan d) : Set (Fin d → ℚ) := ⋃ σ ∈ S.cones, rationalCone σ

variable {m : ℕ}

def projInt (v : Fin (m + 1) → ℤ) : Fin m → ℤ := fun i => v i.castSucc
def projRat (x : Fin (m + 1) → ℚ) : Fin m → ℚ := fun i => x i.castSucc
def heightCoord (x : Fin (m + 1) → ℚ) : ℚ := x (Fin.last m)
def vertical : Fin (m + 1) → ℚ := Pi.single (Fin.last m) 1

def primitivePart {d : ℕ} (v : Fin d → ℤ) : Fin d → ℤ := fun i => v i / Finset.univ.gcd v

def projImage (σ : Finset (Fin (m + 1) → ℤ)) : Finset (Fin m → ℤ) := σ.image (fun v => primitivePart (projInt v))

def ProjectionIndependent (σ : Finset (Fin (m + 1) → ℤ)) : Prop :=
  LinearIndependent ℚ (fun v : (σ : Set (Fin (m + 1) → ℤ)) => projRat (toRatVec (v : Fin (m + 1) → ℤ)))

def IsLowerBoundaryCone (S : SimplicialFan (m + 1)) (σ : Finset (Fin (m + 1) → ℤ)) : Prop :=
  σ ∈ S.cones ∧ ∀ x ∈ rationalCone σ, ∃ ε : ℚ, 0 < ε ∧ ∀ t : ℚ, 0 < t → t < ε → x - t • vertical ∉ S.support
def IsUpperBoundaryCone (S : SimplicialFan (m + 1)) (σ : Finset (Fin (m + 1) → ℤ)) : Prop :=
  σ ∈ S.cones ∧ ∀ x ∈ rationalCone σ, ∃ ε : ℚ, 0 < ε ∧ ∀ t : ℚ, 0 < t → t < ε → x + t • vertical ∉ S.support

def lowerBoundary (S : SimplicialFan (m + 1)) : Set (Fin (m + 1) → ℚ) := ⋃ σ ∈ {σ | IsLowerBoundaryCone S σ}, rationalCone σ
def upperBoundary (S : SimplicialFan (m + 1)) : Set (Fin (m + 1) → ℚ) := ⋃ σ ∈ {σ | IsUpperBoundaryCone S σ}, rationalCone σ

structure IsToricCobordism (S : SimplicialFan (m + 1)) (Δ Δ' : RegularFan m) : Prop where
  eq_zero_of_projRat_eq_neg : ∀ σ ∈ S.cones, ∀ x ∈ rationalCone σ, ∀ y ∈ rationalCone σ, projRat x = - projRat y → x = 0 ∧ y = 0
  lower_projectionIndependent : ∀ σ, IsLowerBoundaryCone S σ → ProjectionIndependent σ
  upper_projectionIndependent : ∀ σ, IsUpperBoundaryCone S σ → ProjectionIndependent σ
  lower_injOn : Set.InjOn projImage {σ | IsLowerBoundaryCone S σ}
  upper_injOn : Set.InjOn projImage {σ | IsUpperBoundaryCone S σ}
  lower_image_eq : (S.cones.filter (IsLowerBoundaryCone S)).image projImage = Δ.cones
  upper_image_eq : (S.cones.filter (IsUpperBoundaryCone S)).image projImage = Δ'.cones
  mem_support_iff : ∀ x, x ∈ S.support ↔ ∃ y₁ ∈ lowerBoundary S, ∃ y₂ ∈ upperBoundary S,
    projRat y₁ = projRat x ∧ projRat y₂ = projRat x ∧ heightCoord y₁ ≤ heightCoord x ∧ heightCoord x ≤ heightCoord y₂

def ProjectionNonsingular (S : SimplicialFan (m + 1)) : Prop :=
  ∀ σ ∈ S.cones, ProjectionIndependent σ → ∃ b : Module.Basis (Fin m) ℤ (Fin m → ℤ), (projImage σ : Set (Fin m → ℤ)) ⊆ Set.range b

def LinearOnCone (F : (Fin (m + 1) → ℚ) → ℚ) (σ : Finset (Fin (m + 1) → ℤ)) (ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ) : Prop :=
  ∀ x ∈ rationalCone σ, F x = ℓ x

structure IsProjectiveToricCobordism (S : SimplicialFan (m + 1)) (Δ₀ : RegularFan m) (F : (Fin (m + 1) → ℚ) → ℚ) : Prop where
  lies_over : ∀ σ ∈ S.cones, ∃ σ₀ ∈ Δ₀.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀
  linear_on_cones : ∀ σ ∈ S.cones, ∃ ℓ, LinearOnCone F σ ℓ
  supporting_linear : ∀ σ₀ ∈ Δ₀.cones, ∀ σ ∈ S.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀ → σ.card = σ₀.card + 1 →
    ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ S.support, projRat x ∈ rationalCone σ₀ → F x ≤ ℓ x ∧ (F x = ℓ x ↔ x ∈ rationalCone σ)
  exists_full_cone_over : ∀ σ₀ ∈ Δ₀.cones, σ₀.Nonempty → ∀ σ ∈ S.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀ →
    ∃ σ' ∈ S.cones, σ ⊆ σ' ∧ projRat '' rationalCone σ' ⊆ rationalCone σ₀ ∧ σ'.card = σ₀.card + 1
  convex_support_over : ∀ σ₀ ∈ Δ₀.cones, Convex ℚ (S.support ∩ projRat ⁻¹' rationalCone σ₀)

def IsFanCircuit (S : SimplicialFan (m + 1)) (σ : Finset (Fin (m + 1) → ℤ)) : Prop :=
  σ ∈ S.cones ∧ ¬ ProjectionIndependent σ ∧ ∀ τ ⊂ σ, ProjectionIndependent τ

def IsGenericFunction (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) : Prop :=
  ∀ σ σ', IsFanCircuit S σ → IsFanCircuit S σ' → σ ≠ σ' → ∀ ℓ ℓ', LinearOnCone F σ ℓ → LinearOnCone F σ' ℓ' → ℓ vertical ≠ ℓ' vertical

def IsWallValue (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) (a : ℚ) : Prop :=
  ∃ σ ℓ, IsFanCircuit S σ ∧ LinearOnCone F σ ℓ ∧ ℓ vertical = a

def fiberMaxLocus (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) (a : ℚ) : Set (Fin (m + 1) → ℚ) :=
  {x | x ∈ S.support ∧ ∀ y ∈ S.support, projRat y = projRat x → F y - a * heightCoord y ≤ F x - a * heightCoord x}

noncomputable def sliceCones (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) (a : ℚ) : Finset (Finset (Fin m → ℤ)) :=
  (S.cones.filter (fun σ => ProjectionIndependent σ ∧ rationalCone σ ⊆ fiberMaxLocus S F a)).image projImage

def ElementaryMove (Δ₀ A B : RegularFan m) : Prop :=
  A.cones = B.cones ∨ (∃ τ, B.IsStarSubdivision A τ ∨ A.IsStarSubdivision B τ) ∨
  ∃ C : RegularFan m, C.IsRefinement Δ₀ ∧ C.IsProjectiveOver Δ₀ ∧ (∃ τ, C.IsStarSubdivision A τ) ∧ ∃ τ', C.IsStarSubdivision B τ'

end Desingularization.WeakFactorization.Fans
