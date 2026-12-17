import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial

universe u

variable (p : ℕ) [Fact p.Prime]

def ExistsLocalCoordinatesAtClosedPoint : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
    ∀ (N : ℕ) (Q : Ideal (MvPolynomial (Fin N) Λ)), IsClosedPointInvertP p Q →
    ∃ (x : Fin (m + N) → MvPolynomial (Fin N) Λ) (h : MvPolynomial (Fin N) Λ), (∀ i, x i ∈ Q) ∧ h ∉ Q ∧
      (∀ f ∈ Q, h * f ∈ Ideal.span (Set.range x)) ∧
      jacobianMinor (fun i : Fin m => D (Fin.natAdd e i)) x id ∉ Q

def IndepAtSpreadsToSpecializations : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ →
    ∀ (N c : ℕ) (Q : Ideal (MvPolynomial (Fin N) Λ)), Q.IsPrime → (p : MvPolynomial (Fin N) Λ) ∉ Q →
    ∀ G : Fin c → MvPolynomial (Fin N) Λ, (∀ k, G k ∈ Q) → IsIndependentAt Q G →
      ∃ g ∉ Q, ∀ Q' : Ideal (MvPolynomial (Fin N) Λ), Q'.IsPrime → Q ≤ Q' → g ∉ Q' → IsIndependentAt Q' G

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
