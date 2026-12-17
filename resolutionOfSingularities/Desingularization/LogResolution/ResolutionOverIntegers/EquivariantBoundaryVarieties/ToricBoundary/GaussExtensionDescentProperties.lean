import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointLaurentExtension
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
universe u

variable (k : Type u) [CommRing k]

def GoodDescendsFromGaussPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ)
  (π : IdealSheaf k K) (A : Subalgebra k K) (S : Set K) (p : ℕ), p.Prime → ¬ IsUnit (p : k) → IsNormalAffineChart A →
  IsGeneratedOn A π S → (∀ R ∈ spec A, (p : K) ∈ π R) →
  ∀ (R : Subalgebra k K) (_ : IsLocalRing R), R ∈ spec A →
    IsLogRegular (extendBoundary (inclusionAlgHom (k := k) (K := K) (j := j)) S) (gaussPoint (j := j) R) → IsLogRegular π R

def GaussExtensionPrincipalDescent : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ)
  (R : Subalgebra k K) (_ : IsLocalRing R), IsNoetherianRing R → IsIntegrallyClosed R → IsFractionRing R K →
  ∀ x ∈ gaussPoint (j := j) R, x ≠ 0 → (∃ f₀ ∈ R, f₀ ≠ 0 ∧ algebraMap K (RationalFunctionField K j) f₀ ∈ radicalIn (gaussPoint (j := j) R) {x}) →
    ∃ f ∈ R, ∃ w, IsUnitIn (gaussPoint (j := j) R) w ∧ x = w * algebraMap K (RationalFunctionField K j) f

def GaussExtensionKrullDimEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ)
  (R : Subalgebra k K) (_ : IsLocalRing R), IsNoetherianRing R →
    ringKrullDim (gaussPoint (j := j) R) = ringKrullDim R

def GaussExtensionRegularityDescent : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ)
  (R : Subalgebra k K) (_ : IsLocalRing R), IsNoetherianRing R →
  ∀ (T : Set K) (T' : Set (RationalFunctionField K j)) (c : ℕ) (y : Fin c → RationalFunctionField K j), T ⊆ R → T' ⊆ gaussPoint (j := j) R →
    spanIn (gaussPoint (j := j) R) T' = spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' T) →
    (∀ i, y i ∈ gaussPoint (j := j) R) → nonUnitsIn (gaussPoint (j := j) R) = spanIn (gaussPoint (j := j) R) (T' ∪ Set.range y) →
    ringKrullDim (gaussPoint (j := j) R ⧸ Ideal.span {x : gaussPoint (j := j) R | (x : RationalFunctionField K j) ∈ T'}) = (c : WithBot ℕ∞) →
    ∃ y' : Fin c → K, (∀ i, y' i ∈ R) ∧ nonUnitsIn R = spanIn R (T ∪ Set.range y') ∧
      ringKrullDim (R ⧸ Ideal.span {x : R | (x : K) ∈ T}) = (c : WithBot ℕ∞)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
