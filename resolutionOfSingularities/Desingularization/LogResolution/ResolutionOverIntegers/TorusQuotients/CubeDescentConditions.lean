import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CoordinateIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices
universe u

variable (k : Type u) [CommRing k]

def UnitLocusIsHomogeneousOpen : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ) (μ : K')
  (F' : EquivariantBoundaryVariety k K' (j + 1)) (m : RationalPowerRatio F) (Ξ₁ : SncModelStructure F'), 0 < c₀ → IsCubeFrame F c₀ μ F' →
  IsOpenSubspace (unitLocus F Ξ₁.V m μ) Ξ₁.V ∧ F'.G.IsCoveredByHomogeneousCharts (unitLocus F Ξ₁.V m μ)

def LogBlowupOpenInModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W U : PointSpace k K) (mm : IdealSheaf k K), F.IsBlowupModel W → IsOpenSubspace U W → F.G.IsCoveredByHomogeneousCharts U →
  (∀ R ∈ U, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) → IsCoherentIdeal U mm → F.G.IsHomogeneousIdeal U mm → (∀ R ∈ U, IsMonomialIdealAt (pullback F.X F.π) mm R) →
  ∃ W', F.IsBlowupModel W' ∧ IsOpenSubspace (normalizedBlowup U mm) W'

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice
