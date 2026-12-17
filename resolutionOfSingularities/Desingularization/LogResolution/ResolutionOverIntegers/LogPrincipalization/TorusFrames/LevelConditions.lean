import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealLevels
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace LevelConditions

section
variable (Λ : Type u) [CommRing Λ]

def PrincipalLocusHomogeneous : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (W D : PointSpace Λ K)
    (J : IdealSheaf Λ K), F.IsBlowupModel W → IsOpenSubspace D W → F.G.IsCoveredByHomogeneousCharts D → F.IsAdmissibleIdeal F.X J →
    F.G.IsCoveredByHomogeneousCharts {R | R ∈ D ∧ IsPrincipalAt (pullback F.X J) R}

end

end LevelConditions
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
