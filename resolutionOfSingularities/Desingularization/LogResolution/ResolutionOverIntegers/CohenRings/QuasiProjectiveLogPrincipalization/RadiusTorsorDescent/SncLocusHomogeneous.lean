import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def SncLocusIsHomogeneous (k : Type u) [CommRing k] {m : ℕ} (t : Fin m → k) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j), BoundaryContainsParameters F t →
    (∀ R ∈ F.X, IsPrincipalAt F.π R) → ∀ W : PointSpace k K, F.IsBlowupModel W → F.G.IsCoveredByHomogeneousCharts {R | R ∈ W ∧ IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
