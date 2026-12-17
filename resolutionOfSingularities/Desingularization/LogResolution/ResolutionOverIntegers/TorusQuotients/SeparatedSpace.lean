import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

def IsSeparatedSpace {k K : Type u} [CommRing k] [Field K] [Algebra k K] (U : PointSpace k K) : Prop :=
  ∀ R ∈ U, ∀ R' ∈ U, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R → Dominates O R' → R = R'

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
