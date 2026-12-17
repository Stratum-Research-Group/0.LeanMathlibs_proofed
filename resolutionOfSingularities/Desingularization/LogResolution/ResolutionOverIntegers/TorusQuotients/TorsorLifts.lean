import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TranscendentalExtensionOfPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
universe u

def IsBoundaryRadiusTorsor {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
    [IsScalarTower k K' K''] {j : ℕ} (F : EquivariantBoundaryVariety k K' j) (Dd : IdealSheaf k K') (r : ℕ) (T : K'') (F'' : EquivariantBoundaryVariety k K'' (j + 1)) :
    Prop :=
  (∀ R ∈ F.X, (1 : K') ∈ Dd R) ∧ RadiusTorsorHypotheses F F.X F.π Dd ∧ IsRadiusTorsorFrame F F.X F.π Dd r T F''

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
