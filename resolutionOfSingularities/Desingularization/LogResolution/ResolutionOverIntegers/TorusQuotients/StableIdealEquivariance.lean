import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsBase (F₀ : EquivariantBoundaryVariety k K 0) : Option ℕ → Prop
  | some N => 1 ≤ N ∧ ∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R
  | none => ∀ R ∈ F₀.X, IsPrincipalAt F₀.π R

def integralClosureIdeal (J : IdealSheaf k K) : IdealSheaf k K := fun R => idealIntegralClosure R (J R)
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
