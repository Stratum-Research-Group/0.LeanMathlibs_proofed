import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeEtaleCondition
open Polynomial IsLocalRing
section
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale : Prop :=
  ∀ (O B K L C : Type u) [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    [CommRing B] [IsDomain B] [Algebra O B] [Algebra.FiniteType O B] [FaithfulSMul O B]
    [Field K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra O L] [IsScalarTower O K L] [IsScalarTower O B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Field C] [IsAlgClosed C] [Algebra K C] (VC : ValuationSubring C) (q : Ideal B) [q.IsPrime],
    (∀ q' : Ideal B, q'.IsPrime → q'.comap (algebraMap O B) = maximalIdeal O → q' = q) →
    q.comap (algebraMap O B) = maximalIdeal O →
    (∀ x : O, algebraMap K C (algebraMap O K x) ∈ VC) →
    (∀ x ∈ maximalIdeal O, VC.valuation (algebraMap K C (algebraMap O K x)) < 1) →
    (∀ sg₁ sg₂ : L →ₐ[K] C,
      (∀ b : B, sg₁ (algebraMap B L b) ∈ VC) → (∀ b ∈ q, VC.valuation (sg₁ (algebraMap B L b)) < 1) →
      (∀ b : B, sg₂ (algebraMap B L b) ∈ VC) → (∀ b ∈ q, VC.valuation (sg₂ (algebraMap B L b)) < 1) →
      sg₁ = sg₂) →
    IsLocalHom (algebraMap O (Localization.AtPrime q)) ∧ Module.Flat O (Localization.AtPrime q) ∧
      Algebra.FormallyUnramified O (Localization.AtPrime q) ∧
      Ideal.map (algebraMap O (Localization.AtPrime q)) (maximalIdeal O) = maximalIdeal (Localization.AtPrime q) ∧
      Function.Surjective (algebraMap O (ResidueField (Localization.AtPrime q)) ∘ fun x => x)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeEtaleCondition
