import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorBase
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

def RegularLocusIsOpenOfFiniteTypeAlgebra (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra Λ R] [Algebra.FiniteType Λ R],
    IsOpen {P : PrimeSpectrum R | IsRegularLocalRing (Localization.AtPrime P.asIdeal)}

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts
