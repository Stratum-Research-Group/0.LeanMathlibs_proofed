import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryRegularOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace OpenLoci

section
variable (k : Type u) [CommRing k]

def DominationLocusIsOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W Y : PointSpace k K),
  (∃ M, F.IsBlowupModel M ∧ IsOpenSubspace W M) → (∃ M, F.IsBlowupModel M ∧ IsOpenSubspace Y M) →
  IsOpenSubspace {R | R ∈ W ∧ ∃ R₁ ∈ Y, Dominates R R₁} W ∧
    (F.G.IsCoveredByHomogeneousCharts W → F.G.IsCoveredByHomogeneousCharts Y → F.G.IsCoveredByHomogeneousCharts {R | R ∈ W ∧ ∃ R₁ ∈ Y, Dominates R R₁})

def PrincipalLocusIsOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K)
  (J : IdealSheaf k K), (∃ M, F.IsBlowupModel M ∧ IsOpenSubspace W M) → F.IsAdmissibleIdeal F.X J →
  IsOpenSubspace {R | R ∈ W ∧ IsPrincipalAt (pullback F.X J) R} W ∧
    (F.G.IsCoveredByHomogeneousCharts W → F.G.IsCoveredByHomogeneousCharts {R | R ∈ W ∧ IsPrincipalAt (pullback F.X J) R})

end

end OpenLoci
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
