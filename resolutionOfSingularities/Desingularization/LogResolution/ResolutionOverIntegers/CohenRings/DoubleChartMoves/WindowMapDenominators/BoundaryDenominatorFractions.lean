import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalExpansionAlongBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

universe u

variable (Λ : Type u) [CommRing Λ]

def BasePointFractionsWithUnitDenominator : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (F₀ : EquivariantBoundaryVariety Λ K 0) {l : ℕ} (X' : FrameOverBase F₀ l K')
  (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (R R0 : Subalgebra Λ K'), Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsLocalSubalgebra Λ R → (∀ a ∈ cB.A, algebraMap K K' a ∈ R) →
  R0 ∈ prodAffineSpace F₀.X X'.v → Dominates R R0 →
  (R0 : Set K') ⊆ fractionsWithDenominatorIn (Algebra.adjoin Λ ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) : Set K')
    {x | IsUnitIn R x}

def ExistsFractionWithBoundaryDenominatorInhomogeneous : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] {m : ℕ} (t : Fin m → Λ) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ}
  (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N →
  ∀ (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (R : Subalgebra Λ K'), R ∈ V →
  (1 : K') ∉ pullback X'.F.X X'.F.π R → (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin Λ ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin Λ ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      s ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R ∧ h = a / s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
