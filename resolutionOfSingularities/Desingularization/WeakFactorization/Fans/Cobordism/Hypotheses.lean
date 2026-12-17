import Desingularization.WeakFactorization.Fans.Cobordism.Defs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

def IsStrictSupportFunction {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : Prop :=
  ∀ σ₀ ∈ Δ₀.cones, ∀ σ ∈ Δ'.cones, rationalCone σ ⊆ rationalCone σ₀ → σ.card = σ₀.card →
    ∃ ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone σ₀, ψ x ≤ ℓ x ∧ (ψ x = ℓ x ↔ x ∈ rationalCone σ)

def CobordismHypotheses {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : Prop := Δ'.IsRefinement Δ₀ ∧ IsStrictSupportFunction Δ₀ Δ' ψ

def RefinementCoversCones : Prop := ∀ {m : ℕ} (Δ₀ A : RegularFan m), A.IsRefinement Δ₀ → ∀ σ₀ ∈ Δ₀.cones, ∀ x ∈ rationalCone σ₀,
  ∃ σ ∈ A.cones, rationalCone σ ⊆ rationalCone σ₀ ∧ σ.card = σ₀.card ∧ x ∈ rationalCone σ

def CoordinateSumLinear : Prop := ∀ {m : ℕ} (Δ₀ : RegularFan m), ∀ σ₀ ∈ Δ₀.cones, ∃ L : (Fin m → ℚ) →ₗ[ℚ] ℚ,
  (∀ x ∈ rationalCone σ₀, coordinateSum Δ₀ x = L x) ∧ ∀ v ∈ σ₀, L (toRatVec v) = 1

def UpperHeightIntegralOnRays : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ w ∈ rays Δ', upperHeight Δ₀ Δ' ψ (toRatVec w) = upperVertexHeight Δ₀ Δ' ψ w ∧ 0 < upperVertexHeight Δ₀ Δ' ψ w

def UpperHeightConcave : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ σ₀ ∈ Δ₀.cones, ∀ Q ∈ Δ'.cones, rationalCone Q ⊆ rationalCone σ₀ → Q.card = σ₀.card →
    ∃ G : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone σ₀, upperHeight Δ₀ Δ' ψ x ≤ G x ∧ (upperHeight Δ₀ Δ' ψ x = G x ↔ x ∈ rationalCone Q)

def CobordismConesClosedUnderFaces : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ σ ∈ cobordismCones Δ₀ Δ' ψ, ∀ τ ⊆ σ, τ ∈ cobordismCones Δ₀ Δ' ψ

def CobordismConesPrimitive : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ σ ∈ cobordismCones Δ₀ Δ' ψ, ∀ v ∈ σ, IsPrimitive v

def CobordismConesLinearIndependent : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ σ ∈ cobordismCones Δ₀ Δ' ψ, LinearIndependent ℚ (fun v : (σ : Set (Fin (m + 1) → ℤ)) => toRatVec (v : Fin (m + 1) → ℤ))

def ExtendsToMaximalCone : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ σ₀ P Q, AdmissibleFacePair Δ₀ Δ' σ₀ P Q → σ₀.Nonempty →
    ∃ C ∈ maximalConesOver Δ₀ Δ' ψ σ₀, P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) ⊆ C

def ConesOverAreAdmissible : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ σ ∈ cobordismCones Δ₀ Δ' ψ, ∀ σ₀ ∈ Δ₀.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀ →
    ∃ P Q, AdmissibleFacePair Δ₀ Δ' σ₀ P Q ∧ σ = P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)

def RestrictsOverCones : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ σ ∈ cobordismCones Δ₀ Δ' ψ, ∀ ρ₀ ∈ Δ₀.cones, ∀ x ∈ rationalCone σ, projRat x ∈ rationalCone ρ₀ →
    ∃ σ' ⊆ σ, σ' ∈ cobordismCones Δ₀ Δ' ψ ∧ projRat '' rationalCone σ' ⊆ rationalCone ρ₀ ∧ x ∈ rationalCone σ'

def ExistsConvexHeightBase : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∃ D, IsConvexHeightBase Δ₀ Δ' ψ D

def CobordismConesMeetInFaces : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ σ ∈ cobordismCones Δ₀ Δ' ψ, ∀ τ ∈ cobordismCones Δ₀ Δ' ψ, rationalCone σ ∩ rationalCone τ = rationalCone (σ ∩ τ)

def SupportCharacterization : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ S : SimplicialFan (m + 1), S.cones = cobordismCones Δ₀ Δ' ψ →
    ∀ x, x ∈ S.support ↔ projRat x ∈ Δ₀.support ∧ 0 ≤ heightCoord x ∧ heightCoord x ≤ upperHeight Δ₀ Δ' ψ (projRat x)

def LowerFacesCharacterization : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ S : SimplicialFan (m + 1), S.cones = cobordismCones Δ₀ Δ' ψ →
    ∀ σ, IsLowerBoundaryCone S σ ↔ ∃ P ∈ Δ₀.cones, σ = P.image lowerVertex

def UpperFacesCharacterization : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ S : SimplicialFan (m + 1), S.cones = cobordismCones Δ₀ Δ' ψ →
    ∀ σ, IsUpperBoundaryCone S σ ↔ ∃ Q ∈ Δ'.cones, σ = Q.image (upperVertex Δ₀ Δ' ψ)

def CobordismConesIsToricCobordism : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ S : SimplicialFan (m + 1), S.cones = cobordismCones Δ₀ Δ' ψ → IsToricCobordism S Δ₀ Δ'

def CobordismConesIsProjective : Prop := ∀ {m : ℕ} (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ), CobordismHypotheses Δ₀ Δ' ψ →
  ∀ S : SimplicialFan (m + 1), S.cones = cobordismCones Δ₀ Δ' ψ → IsProjectiveToricCobordism S Δ₀ (heightInterpolant Δ₀ Δ' ψ)

end Desingularization.WeakFactorization.Fans.Cobordism
