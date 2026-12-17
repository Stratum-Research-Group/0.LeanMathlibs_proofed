import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

variable (k : Type u) [CommRing k]

def IsLocalSubalgebra {L : Type u} [Field L] [Algebra k L] (R : Subalgebra k L) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y

def SecondCenterGeneratorMonomial : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (J : IdealSheaf k K')
  (R R1 : Subalgebra k K'), IsLocalSubalgebra k R → X'.F.IsAdmissibleIdeal X'.F.X J → R1 ∈ X'.F.X → Dominates R R1 →
  ∀ j ∈ J R1, j ≠ 0 → (∀ f ∈ J R1, f / j ∈ R) → j ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R

def FirstCenterGeneratorMonomial : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (I : IdealSheaf k K')
  (R R1 R0 : Subalgebra k K'), IsLocalSubalgebra k R → IsCoherentIdeal (prodAffineSpace F₀.X X'.v) I →
  (∀ R' ∈ prodAffineSpace F₀.X X'.v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π X'.v) I R') → R1 ∈ X'.F.X → R0 ∈ prodAffineSpace F₀.X X'.v →
  Dominates R R1 → Dominates R1 R0 →
  ∀ i ∈ I R0, i ≠ 0 → (∀ f ∈ I R0, f / i ∈ R1) → i ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
