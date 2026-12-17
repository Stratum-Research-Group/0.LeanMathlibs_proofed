import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteOfFiniteType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {Y Y' : Scheme.{u}} [IsIntegral Y]
    (g : Y ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (ν : Y' ⟶ Y), LocallyOfFiniteType g →
    CharZero Y.functionField → _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization ν → IsFinite ν

end

end Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditionsSupplement
