import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace LogBlowupTower
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def IsRegularSncLogBlowupStep (W' W'' : PointSpace Λ K) (mm : IdealSheaf Λ K) : Prop :=
  IsRegularLogBlowupStep F W' W'' mm ∧ ∀ R ∈ W'', IsStrictNormalCrossingsPrincipal (StablePrincipalization.frameBoundaryIdeal F) R

end
end LogBlowupTower
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
