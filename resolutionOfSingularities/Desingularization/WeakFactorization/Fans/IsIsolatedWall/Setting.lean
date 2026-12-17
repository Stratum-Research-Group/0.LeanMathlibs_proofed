import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

def IsUpperCone {m : ℕ} (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) (t : ℚ) (η : Finset (Fin (m + 1) → ℤ)) : Prop :=
  η ∈ S.cones ∧ ProjectionIndependent η ∧ rationalCone η ⊆ fiberMaxLocus S F t

structure IsIsolatedWall {m : ℕ} (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ)
    (σ : Finset (Fin (m + 1) → ℤ)) (β : (Fin (m + 1) → ℤ) → ℚ) (a b c : ℚ) : Prop where
  ref : Δ.IsRefinement Δ₀
  ref' : Δ'.IsRefinement Δ₀
  cobordism : IsToricCobordism S Δ Δ'
  projective : IsProjectiveToricCobordism S Δ₀ F
  generic : IsGenericFunction S F
  nons : ProjectionNonsingular S
  circuit : IsFanCircuit S σ
  exists_linear_slope_eq : ∃ ℓ, LinearOnCone F σ ℓ ∧ ℓ vertical = c
  lower_lt_wall : a < c
  wall_lt_upper : c < b
  not_isWall_of_ne : ∀ d, a ≤ d → d ≤ b → d ≠ c → ¬ IsWallValue S F d
  vertical_eq_sum : vertical = ∑ u ∈ σ, β u • toRatVec u
  coeff_ne_zero : ∀ u ∈ σ, β u ≠ 0

def ExchangeMove : Prop := ∀ (m : ℕ) (Δ₀ A B : RegularFan m) (N P : Finset (Fin m → ℤ)),
  A.IsRefinement Δ₀ → A.IsProjectiveOver Δ₀ → N ∈ A.cones → P ∈ B.cones → N.Nonempty → P.Nonempty →
  ∑ v ∈ N, v = ∑ v ∈ P, v →
  (∀ σ, (σ ∈ A.cones ∧ ¬ N ⊆ σ) ↔ (σ ∈ B.cones ∧ ¬ P ⊆ σ)) →
  (∀ ρ, (ρ ∈ A.cones ∧ ¬ N ⊆ ρ ∧ ρ ∪ N ∈ A.cones) ↔ (ρ ∈ B.cones ∧ ¬ P ⊆ ρ ∧ ρ ∪ P ∈ B.cones)) →
  ElementaryMove Δ₀ A B

def CircuitSplits : Prop := ∀ (m : ℕ) (Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (σ : Finset (Fin (m + 1) → ℤ)),
  IsToricCobordism S Δ Δ' → ProjectionNonsingular S → IsFanCircuit S σ →
  ∃ β : (Fin (m + 1) → ℤ) → ℚ, vertical = ∑ u ∈ σ, β u • toRatVec u ∧ (∀ u ∈ σ, β u ≠ 0) ∧
    (σ.filter (fun u => 0 < β u)).Nonempty ∧ (σ.filter (fun u => β u < 0)).Nonempty ∧
    ProjectionIndependent (σ.filter (fun u => 0 < β u)) ∧ ProjectionIndependent (σ.filter (fun u => β u < 0)) ∧
    ∑ v ∈ projImage (σ.filter (fun u => 0 < β u)), v = ∑ v ∈ projImage (σ.filter (fun u => β u < 0)), v

def UpperCircuitSides : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) σ β (a b c : ℚ),
  IsIsolatedWall Δ₀ Δ Δ' S F σ β a b c →
  IsUpperCone S F a (σ.filter (fun u => 0 < β u)) ∧ IsUpperCone S F b (σ.filter (fun u => β u < 0)) ∧
  (∀ η, IsUpperCone S F a η → ¬ σ.filter (fun u => β u < 0) ⊆ η) ∧ (∀ η, IsUpperCone S F b η → ¬ σ.filter (fun u => 0 < β u) ⊆ η)

def UpperConesStay : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) σ β (a b c : ℚ),
  IsIsolatedWall Δ₀ Δ Δ' S F σ β a b c →
  (∀ η, IsUpperCone S F a η → ¬ σ.filter (fun u => 0 < β u) ⊆ η → IsUpperCone S F b η) ∧
  (∀ η, IsUpperCone S F b η → ¬ σ.filter (fun u => β u < 0) ⊆ η → IsUpperCone S F a η)

def UpperConesFlip : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) σ β (a b c : ℚ),
  IsIsolatedWall Δ₀ Δ Δ' S F σ β a b c →
  (∀ ρ, IsUpperCone S F a (ρ ∪ σ.filter (fun u => 0 < β u)) → ¬ σ.filter (fun u => 0 < β u) ⊆ ρ →
    IsUpperCone S F b (ρ ∪ σ.filter (fun u => β u < 0))) ∧
  (∀ ρ, IsUpperCone S F b (ρ ∪ σ.filter (fun u => β u < 0)) → ¬ σ.filter (fun u => β u < 0) ⊆ ρ →
    IsUpperCone S F a (ρ ∪ σ.filter (fun u => 0 < β u)))

def UpperInjective : Prop := ∀ (m : ℕ) (Δ₀ Δ Δ' : RegularFan m) (S : SimplicialFan (m + 1)) (F : (Fin (m + 1) → ℚ) → ℚ) (t : ℚ),
  IsToricCobordism S Δ Δ' → IsProjectiveToricCobordism S Δ₀ F → ¬ IsWallValue S F t →
  ∀ η₁ η₂ u v, IsUpperCone S F t η₁ → IsUpperCone S F t η₂ → u ∈ η₁ → v ∈ η₂ → primitivePart (projInt u) = primitivePart (projInt v) → u = v

end Desingularization.WeakFactorization.Fans
