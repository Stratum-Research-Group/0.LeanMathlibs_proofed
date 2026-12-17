import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

open Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

namespace RationalBaseChange

instance instNoZeroDivisorsUliftInt : NoZeroDivisors uliftInt.{u} :=
  ⟨fun {a b} h => by
    have h' : a.down * b.down = 0 := congrArg ULift.down h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact Or.inl (ULift.ext h1)
    · exact Or.inr (ULift.ext h1)⟩

end RationalBaseChange

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
