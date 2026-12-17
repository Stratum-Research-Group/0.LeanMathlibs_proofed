import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses

universe u

variable (k : Type u) [CommRing k]

def NormalizedBlowupIsNormalVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K) J,
  IsNormalVariety W → F.G.IsCoveredByHomogeneousCharts W → IsCoherentIdeal W J → F.G.IsHomogeneousIdeal W J →
  IsNormalVariety (normalizedBlowup W J) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup W J) ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
  (∀ R ∈ W, (1 : K) ∈ J R → R ∈ normalizedBlowup W J) ∧
  ∀ w : LocalSeminorm k K, (∃ R ∈ W, w.IsCentredAt R) → (∃ R ∈ W, R = w.R ∧ (1 : K) ∈ J R) → ∃! R', R' ∈ normalizedBlowup W J ∧ w.IsCentredAt R'

def NormalizedBlowupComp : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) J J',
  F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal (normalizedBlowup F.X J) J' → ∃ (J'' : IdealSheaf k K) (d : ℕ), F.IsAdmissibleIdeal F.X J'' ∧
    normalizedBlowup F.X J'' = normalizedBlowup (normalizedBlowup F.X J) J' ∧
    ∀ w ∈ F.tube F.X, idealNorm F.X J'' w = idealNorm F.X J w ^ d * idealNorm (normalizedBlowup F.X J) J' w

def ExtendByClosureAdmissible : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V J,
  F.IsBlowupModel W → IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByHomogeneousCharts V → F.IsAdmissibleIdeal V J →
  F.IsAdmissibleIdeal W (extendByClosure V J) ∧ ∀ R ∈ V, extendByClosure V J R = J R

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
