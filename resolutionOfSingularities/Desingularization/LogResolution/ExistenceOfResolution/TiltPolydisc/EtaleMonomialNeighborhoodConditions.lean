import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeEtaleCondition
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleMonomialNeighborhoodConditions
open IsLocalRing
section
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularMonomialDescendsFromUniquePrime : Prop :=
  ∀ (O B K L C : Type u) [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    [CommRing B] [IsDomain B] [Algebra O B] [Algebra.FiniteType O B] [FaithfulSMul O B]
    [Field K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra O L] [IsScalarTower O K L] [IsScalarTower O B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Field C] [IsAlgClosed C] [Algebra K C] (VC : ValuationSubring C) (q : Ideal B) [q.IsPrime]
    (s : ℕ) (x' : Fin s → Localization.AtPrime q) (α' : Fin s → ℕ) (π₀ : O),
    (∀ q' : Ideal B, q'.IsPrime → q'.comap (algebraMap O B) = maximalIdeal O → q' = q) →
    q.comap (algebraMap O B) = maximalIdeal O →
    (∀ x : O, algebraMap K C (algebraMap O K x) ∈ VC) →
    (∀ x ∈ maximalIdeal O, VC.valuation (algebraMap K C (algebraMap O K x)) < 1) →
    (∀ sg₁ sg₂ : L →ₐ[K] C,
      (∀ b : B, sg₁ (algebraMap B L b) ∈ VC) → (∀ b ∈ q, VC.valuation (sg₁ (algebraMap B L b)) < 1) →
      (∀ b : B, sg₂ (algebraMap B L b) ∈ VC) → (∀ b ∈ q, VC.valuation (sg₂ (algebraMap B L b)) < 1) →
      sg₁ = sg₂) →
    IsRegularLocalRing (Localization.AtPrime q) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x' → (∀ l, 1 ≤ α' l) →
    Ideal.span {algebraMap O (Localization.AtPrime q) π₀} = Ideal.span {∏ l, x' l ^ α' l} →
    (∀ l l', (Ideal.span {x' l}).comap (algebraMap O (Localization.AtPrime q)) =
      (Ideal.span {x' l'}).comap (algebraMap O (Localization.AtPrime q)) → l = l') →
    IsRegularLocalRing O ∧ ∃ x0 : Fin s → O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x0 ∧
      (∀ l, ∃ w : Localization.AtPrime q, IsUnit w ∧ algebraMap O (Localization.AtPrime q) (x0 l) = x' l * w) ∧
      Ideal.span {π₀} = Ideal.span {∏ l, x0 l ^ α' l}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasEtaleMonomialNeighborhood {k K : Type u} [CommRing k] [Field K] [Algebra k K] (O₀ : Subalgebra k K) (π₀ : O₀) : Prop :=
  ∃ (_ : IsLocalRing O₀) (_ : IsNoetherianRing O₀) (_ : IsIntegrallyClosed O₀) (_ : IsFractionRing O₀ K)
    (B L C : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra O₀ B) (_ : Algebra.FiniteType O₀ B)
    (_ : FaithfulSMul O₀ B) (_ : Field L) (_ : Algebra B L) (_ : IsFractionRing B L) (_ : Algebra K L)
    (_ : Algebra O₀ L) (_ : IsScalarTower O₀ K L) (_ : IsScalarTower O₀ B L) (_ : FiniteDimensional K L)
    (_ : Algebra.IsSeparable K L) (_ : Field C) (_ : IsAlgClosed C) (_ : Algebra K C) (VC : ValuationSubring C)
    (q : Ideal B) (_ : q.IsPrime) (s : ℕ) (x' : Fin s → Localization.AtPrime q) (α' : Fin s → ℕ),
    (∀ q' : Ideal B, q'.IsPrime → q'.comap (algebraMap O₀ B) = maximalIdeal O₀ → q' = q) ∧
    q.comap (algebraMap O₀ B) = maximalIdeal O₀ ∧
    (∀ x : O₀, algebraMap K C (x : K) ∈ VC) ∧
    (∀ x ∈ maximalIdeal O₀, VC.valuation (algebraMap K C (x : K)) < 1) ∧
    (∀ sg₁ sg₂ : L →ₐ[K] C,
      (∀ b : B, sg₁ (algebraMap B L b) ∈ VC) → (∀ b ∈ q, VC.valuation (sg₁ (algebraMap B L b)) < 1) →
      (∀ b : B, sg₂ (algebraMap B L b) ∈ VC) → (∀ b ∈ q, VC.valuation (sg₂ (algebraMap B L b)) < 1) →
      sg₁ = sg₂) ∧
    IsRegularLocalRing (Localization.AtPrime q) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x' ∧ (∀ l, 1 ≤ α' l) ∧
    Ideal.span {algebraMap O₀ (Localization.AtPrime q) π₀} = Ideal.span {∏ l, x' l ^ α' l} ∧
    (∀ l l', (Ideal.span {x' l}).comap (algebraMap O₀ (Localization.AtPrime q)) =
      (Ideal.span {x' l'}).comap (algebraMap O₀ (Localization.AtPrime q)) → l = l')

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleMonomialNeighborhoodConditions
