import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictLogResolution.InvertibleOnStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.LogResolutionOfComponentLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.ComponentLogResolutionEqualChar
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.LogResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.ComponentLogResolutionMixedChar
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings

theorem strictLogResolutionByBlowup_of_invertible (h0 : HasLogResolutionInvertibleOnStrictNormalCrossingsOfLocal.{u}) (hs : HasStrictLogResolutionOfInvertibleOnStrictNormalCrossings.{u}) : StrictLogResolutionByBlowup.{u} := by
  intro X _ hX hR hF B hS hB
  refine hs X hX B (h0 X hX hR B hS hB fun x _ => ?_)
  by_cases h : ringChar (X.residueField x) = 0
  · exact LocalLogResolutionByCharacteristic.localLogResolution_stalk_of_ringChar_eq_zero isQuasiExcellentRingStalkOfIsQuasiExcellent localLogResolutionOfRationalAlgebra X hX x h
  · exact LocalLogResolutionByCharacteristic.localLogResolution_stalk_of_ringChar_ne_zero (localLogResolutionOfRegularFormalFibersPosResidueChar_of_componentLogResolution componentLogResolutionEqualChar componentLogResolutionMixedChar) X hX hF x h

theorem strictLogResolutionOfPosCharBoundary_of_invertible (h0 : HasLogResolutionInvertibleOnStrictNormalCrossingsOfLocal.{u}) (hs : HasStrictLogResolutionOfInvertibleOnStrictNormalCrossings.{u}) : StrictLogResolutionOfPosCharBoundary.{u} := by
  intro X _ hX hR hF B hS hB hc
  exact hs X hX B (h0 X hX hR B hS hB fun x hx =>
    LocalLogResolutionByCharacteristic.localLogResolution_stalk_of_ringChar_ne_zero (localLogResolutionOfRegularFormalFibersPosResidueChar_of_componentLogResolution componentLogResolutionEqualChar componentLogResolutionMixedChar) X hX hF x (hc x hx))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
