import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FaithfulChartData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LexGrading
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart

def HomogeneousLocalTiltExists (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra Λ A] [Algebra.FiniteType Λ A] (j : ℕ)
    (𝒜 : (Fin j → ℤ) → Submodule Λ A) [GradedAlgebra 𝒜] (q : Ideal A) [q.IsPrime], q.IsHomogeneous 𝒜 →
  ∀ (R0 : Type u) [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q]
    (r : ℕ) (x : Fin r → A) (α : Fin r → ℕ) (dx : Fin r → Fin j → ℤ),
    (∀ i, x i ∈ 𝒜 (dx i)) → (∃ i, α i ≠ 0) →
    (∀ a ∈ maximalIdeal Λ, algebraMap A R0 (algebraMap Λ A a) ∈ Ideal.span {algebraMap A R0 (monomial x α)}) →
    (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) = nonunits R0 →
    ringKrullDim R0 = r →
    ∃ (h : A) (dh : Fin j → ℤ), h ∈ 𝒜 dh ∧ h ∉ q ∧
      ∃ (Rb : Type u) (_ : CommRing Rb) (_ : Algebra κ Rb) (_ : Algebra.FiniteType κ Rb)
        (ℬ : (Fin j → ℤ) → Submodule κ Rb) (_ : GradedAlgebra ℬ)
        (X : Fin r → Rb) (eb : Rb ⧸ Ideal.span {monomial X α} ≃+*
          Localization.Away h ⧸ Ideal.span {algebraMap A (Localization.Away h) (monomial x α)}),
        IsSMulRegular Rb (monomial X α) ∧ (∀ i, X i ∈ ℬ (dx i)) ∧
        (∀ i, eb (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) (x i))) ∧
        (∀ (l : Fin j → ℤ) (a : A), a ∈ 𝒜 l → ∃ b ∈ ℬ l,
          eb (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) a)) ∧
        (∀ (l : Fin j → ℤ) (b : Rb), b ∈ ℬ l → ∃ (k : ℕ) (a : A), a ∈ 𝒜 (l + k • dh) ∧
          eb (Ideal.Quotient.mk _ b) * Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) (h ^ k)) =
            Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) a))

def HomogeneousLogChartExistsAtPrime (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra Λ A] [Algebra.FiniteType Λ A] (j : ℕ)
    (𝒜 : (Fin j → ℤ) → Submodule Λ A) [GradedAlgebra 𝒜] (q : Ideal A) [q.IsPrime], q.IsHomogeneous 𝒜 →
  ∀ (R0 : Type u) [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q]
    (r : ℕ) (x : Fin r → A) (α : Fin r → ℕ) (g1 : A) (dx : Fin r → Fin j → ℤ),
    (∀ i, x i ∈ 𝒜 (dx i)) → (∃ i, α i ≠ 0) → (p : A) = monomial x α * g1 →
    (∀ i, algebraMap A R0 (algebraMap Λ A (t i)) ∈ Ideal.span {algebraMap A R0 (monomial x α)}) →
    (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) = nonunits R0 →
    ringKrullDim R0 = r →
    ∃ (h : A) (dh : Fin j → ℤ), h ∈ 𝒜 dh ∧ h ∉ q ∧
      ∃ (n : ℕ) (α' : Fin n → ℕ) (tA : Fin n → A) (wt : Fin n → Fin j → ℤ),
        (∀ i, tA i ∈ 𝒜 (wt i)) ∧ monomial tA α' = monomial x α ∧
        ∀ (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away h B],
        ∃ (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin n → Rb)
          (eb : Rb ⧸ Ideal.span {monomial tb α'} ≃+* B ⧸ Ideal.span {algebraMap A B (monomial tA α')}),
          IsSMulRegular B (algebraMap A B (monomial tA α')) ∧
          IsPBasisOfRing p tb ∧ (∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (algebraMap A B (tA i))) ∧
          ∀ (Q : Ideal B) [Q.IsPrime], algebraMap A B (monomial tA α') ∈ Q →
            ∀ (L : Type u) [CommRing L] [Algebra B L] [IsLocalization.AtPrime L Q],
              ∃ (_ : IsLocalRing L) (_ : CharP (IsLocalRing.ResidueField L) p) (d : ℕ)
                (b : Fin d → IsLocalRing.ResidueField L),
                Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b ∧ ringKrullDim L + (d : WithBot ℕ∞) = (n : WithBot ℕ∞)

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
