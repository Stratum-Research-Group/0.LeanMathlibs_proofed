import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LocalCoordinatesAtClosedPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

universe u

variable (p : ℕ) [Fact p.Prime]

def RegularLocusOpenOfBase : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → RegularLocusOpen Λ

noncomputable def parameterVariableCoordinates {Λ : Type u} [CommRing Λ] {m : ℕ} (t : Fin m → Λ) (N : ℕ) :
    Fin (m + N) → MvPolynomial (Fin N) Λ :=
  Fin.append (fun i => MvPolynomial.C (t i)) (fun j => MvPolynomial.X j)

def ExistsSeparablePolynomialAtClosedPoint : Prop :=
  ∀ (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), FrobeniusLiftBase Λ p κ red s t φ → ∀ D : Fin (e + m) → Derivation ℤ Λ Λ, IsDualToCoordinates s t D →
    ∀ (N : ℕ) (Q : Ideal (MvPolynomial (Fin N) Λ)), IsClosedPointInvertP p Q → ∀ k : Fin (m + N),
      ∃ P : Polynomial Λ, (∀ (n : ℕ) (i : Fin m), D (Fin.natAdd e i) (P.coeff n) = 0) ∧
        Polynomial.aeval (parameterVariableCoordinates t N k) P ∈ Q ∧ Polynomial.aeval (parameterVariableCoordinates t N k) (Polynomial.derivative P) ∉ Q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
