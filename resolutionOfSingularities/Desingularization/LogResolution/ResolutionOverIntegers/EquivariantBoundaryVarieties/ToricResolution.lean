import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsGoodOverBase (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K) : Prop :=
  IsNormalVariety X ∧ IsCoherentIdeal X π₀ ∧ IsNormalVariety V ∧ LiesOver V X ∧ ∀ R ∈ V, IsLogRegular (pullback X π₀) R

end

variable (k : Type u) [CommRing k]

def MonomialIdealInvariant : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V m,
  F.IsBlowupModel W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, IsLogRegular (pullback F.X F.π) R) → IsCoherentIdeal V m →
  (∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) m R) → F.G.IsHomogeneousIdeal V m

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
