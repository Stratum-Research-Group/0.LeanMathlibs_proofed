import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

variable (k : Type u) [CommRing k]

def fractionsWithDenominatorIn {L : Type u} [Field L] (A M : Set L) : Set L := {h | ∃ a ∈ A, ∃ s ∈ A, s ∈ M ∧ h = a / s}

def IsIntegrallyClosedIn {L : Type u} [Field L] [Algebra k L] (T : Subalgebra k L) : Prop := ∀ x : L, IsIntegral T x → x ∈ T

def NormalizedBlowupDenominator : Prop := ∀ (L : Type u) [Field L] [Algebra k L] (T R1 : Subalgebra k L) (J : Set L) (j : L),
  IsIntegrallyClosedIn k T → j ∈ J → j ≠ 0 → J ⊆ T →
  R1 ∈ spec (normalization (Algebra.adjoin k ((T : Set L) ∪ (fun f => f / j) '' J))) →
  ∀ h ∈ R1, ∃ x ∈ T, ∃ y ∈ T, ∃ m : ℕ, y ≠ 0 ∧ h = x / y ∧ IsUnitIn R1 (y / j ^ m)

def IntegrallyClosedLocalization : Prop := ∀ (L : Type u) [Field L] [Algebra k L] (A : Subalgebra k L) (P : Ideal A), P.IsPrime →
  IsIntegrallyClosedIn k A → IsIntegrallyClosedIn k (localizationAt A P)

def IntegrallyClosedNormalization : Prop := ∀ (L : Type u) [Field L] [Algebra k L] (A : Subalgebra k L), IsIntegrallyClosedIn k (normalization A)

def IntegrallyClosedAdjoinIndependent : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {l : ℕ} (A : Subalgebra k K) (v : Fin l → K'), AlgebraicIndependent K v →
  IntermediateField.adjoin K (Set.range v) = ⊤ → IsIntegrallyClosedIn k A →
  IsIntegrallyClosedIn k (Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v))

def SeparatedDominatedUnique : Prop := ∀ (L : Type u) [Field L] [Algebra k L] (X : PointSpace k L) (R R1 R2 : Subalgebra k L),
  IsNormalVariety X → (∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y) → R1 ∈ X → R2 ∈ X →
  Dominates R R1 → Dominates R R2 → R1 = R2

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
