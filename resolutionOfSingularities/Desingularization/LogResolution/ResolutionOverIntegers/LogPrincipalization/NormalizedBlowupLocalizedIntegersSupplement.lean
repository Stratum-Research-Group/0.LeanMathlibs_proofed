import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModelNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegersSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.isNoetherianRing_intLocalizationAtPrime (p : ℕ) [Fact p.Prime] : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)

end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegersSupplement
