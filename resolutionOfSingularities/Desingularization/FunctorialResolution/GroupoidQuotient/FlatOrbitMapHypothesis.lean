import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
universe u

namespace Desingularization.FunctorialResolution.GroupoidQuotient

noncomputable section

def FlatOrbitMapOverDenseOpen : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (r L N : ℕ)
    (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (f : R),
    f ≠ 0 → IsRepresentation ρ →
    (∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D), IsUnit (σ f) →
      invariantEval κ N σ (g * g₀⁻¹) = (representationEval ρ g₀ 1 1).mulVec (invariantEval κ N σ g)) →
    ∃ f' : R, f' ≠ 0 ∧ f ∣ f' ∧ ∀ c : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r f',
      (∀ i, c (MvPolynomial.X i) = orbitCoordinateValue f' κ N i) → (RingHom.kerLift c.toRingHom).Flat

end

end Desingularization.FunctorialResolution.GroupoidQuotient
