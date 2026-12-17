import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionSpanMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart

open IsLocalRing

def LocalTiltExists (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra Λ A] [Algebra.FiniteType Λ A] (q : Ideal A) [q.IsPrime]
    (R0 : Type u) [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q]
    (r : ℕ) (x : Fin r → A) (α : Fin r → ℕ),
    (∃ i, α i ≠ 0) →
    (∀ a ∈ maximalIdeal Λ, algebraMap A R0 (algebraMap Λ A a) ∈ Ideal.span {algebraMap A R0 (monomial x α)}) →
    (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) = nonunits R0 →
    ringKrullDim R0 = r →
    ∃ h : A, h ∉ q ∧ ∃ (Rb : Type u) (_ : CommRing Rb) (_ : Algebra κ Rb) (_ : Algebra.FiniteType κ Rb)
      (X : Fin r → Rb) (eb : Rb ⧸ Ideal.span {monomial X α} ≃+*
        Localization.Away h ⧸ Ideal.span {algebraMap A (Localization.Away h) (monomial x α)}),
      IsSMulRegular Rb (monomial X α) ∧
        ∀ i, eb (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) (x i))

end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
