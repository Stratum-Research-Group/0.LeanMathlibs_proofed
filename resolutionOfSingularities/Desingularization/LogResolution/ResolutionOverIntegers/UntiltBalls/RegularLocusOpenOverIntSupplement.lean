import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenOverInt
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenOverIntSupplement
section

open AlgebraicGeometry

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchemeRegularLocusOpenOverInt : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}), LocallyOfFiniteType f → IsOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.regularLocus X)

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenOverIntSupplement
