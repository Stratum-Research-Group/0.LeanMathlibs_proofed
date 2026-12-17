import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

def RegularSystemOfParametersOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A R : Subalgebra k K) (r c : ℕ)
  (x : Fin r → K) (y : Fin c → K), IsNormalAffineChart A → R ∈ spec A → (∀ i, x i ∈ R) → (∀ i, x i ≠ 0) → (∀ j, y j ∈ R) →
  nonUnitsIn R = spanIn R (Set.range x ∪ Set.range y) → ringKrullDim R = ((r + c : ℕ) : WithBot ℕ∞) →
  ∃ s ∈ A, IsUnitIn R s ∧ (∀ i, x i ∈ away A s) ∧ ∀ R' ∈ spec (away A s), ∃ (c' : ℕ) (y' : Fin c' → K),
    (∀ j, y' j ∈ R') ∧ nonUnitsIn R' = spanIn R' (x '' {i | x i ∈ nonUnitsIn R'} ∪ Set.range y') ∧
    ringKrullDim R' = ((Nat.card {i // x i ∈ nonUnitsIn R'} + c' : ℕ) : WithBot ℕ∞)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
