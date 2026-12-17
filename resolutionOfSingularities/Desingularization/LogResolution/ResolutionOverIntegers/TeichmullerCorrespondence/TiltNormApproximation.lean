import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

open Polynomial

universe u

def CharpolyRootIffAlgHomEval : Prop :=
  ∀ (K R : Type u) [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R] [Module.Finite K R] (c : R) (x : K),
    (LinearMap.mulLeft K c).charpoly.IsRoot x ↔ ∃ ψ : R →ₐ[K] K, ψ c = x

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
