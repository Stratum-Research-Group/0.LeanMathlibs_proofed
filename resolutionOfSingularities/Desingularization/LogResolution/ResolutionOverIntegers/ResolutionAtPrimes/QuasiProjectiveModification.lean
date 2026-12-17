import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

def SmoothOfRegularOverCharZeroField : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFinitePresentation f] (y : Y), IsRegularLocalRing (Y.presheaf.stalk y) → y ∈ f.smoothLocus

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification
