import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.RelativeExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsSncWithDivisorsPrincipal (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (R : Subalgebra k K) : Prop :=
  IsSncWithDivisors π D R ∧ IsPrincipalAt π R

def IsLogRegularWithDivisorsPrincipal (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (R : Subalgebra k K) : Prop :=
  IsLogRegularWithDivisors π D R ∧ IsPrincipalAt π R

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
