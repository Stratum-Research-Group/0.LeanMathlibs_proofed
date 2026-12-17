import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RationalFiberReduced
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RationalFiberReducedSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalFiberResolution.RationalFiberResolution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalFiberResolution.isPreimmersion_specMap_intToRat : IsPreimmersion (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}) := by
  let := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}.hom.toAlgebra
  have : IsLocalization (nonZeroDivisors _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalBaseChange.isLocalization_intCastRat.{u}
  exact IsPreimmersion.of_isLocalization (nonZeroDivisors _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u})

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalFiberResolution.charZero_uliftRat : CharZero (ULift.{u} ℚ) :=
  charZero_of_injective_ringHom (ULift.ringEquiv (R := ℚ)).symm.toRingHom.injective

end

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalFiberResolution.RationalFiberResolution
