import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StrictLogResolutionFFiniteDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictLogResolution.StrictLogResolutionByBlowup
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace FrobeniusFiniteLocalResolution

theorem localLogResolution_stalk_of_isFrobeniusFinite (hP : LocalLogResolutionOfRegularFormalFibersPosResidueChar.{u}) (X : Scheme.{u}) [IsNoetherian X] (hX : CohenStructureAndGRings.IsLocallyQuasiExcellent X) (x : X)
    (hFx : ∀ (p : ℕ) [Fact p.Prime] [CharP (X.residueField x) p], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p (X.residueField x))
    (hx : ringChar (X.residueField x) ≠ 0) : LocalLogResolution.{u} (X.presheaf.stalk x) := by
  have hp : (ringChar (X.residueField x)).Prime :=
    (CharP.char_is_prime_or_zero (X.residueField x) (ringChar (X.residueField x))).resolve_right hx
  have : Fact (ringChar (X.residueField x)).Prime := ⟨hp⟩
  exact hP (ringChar (X.residueField x)) (X.presheaf.stalk x) (CohenStructureAndGRings.stalkToCompletionIsRegular X hX x)
    (@hFx (ringChar (X.residueField x)) ⟨hp⟩ (ringChar.charP (X.residueField x)))

end FrobeniusFiniteLocalResolution

theorem strictLogResolutionOfFFiniteBoundary : StrictLogResolutionOfFFiniteBoundary.{u} := by
  intro X _ hX hR B hS hB hF
  refine InvertibleOnStrictNormalCrossings.hasStrictLogResolutionOfInvertibleOnStrictNormalCrossings X hX B (hasLogResolutionInvertibleOnStrictNormalCrossingsOfLocal X hX hR B hS hB fun x hx => ?_)
  by_cases h : ringChar (X.residueField x) = 0
  · exact LocalLogResolutionByCharacteristic.localLogResolution_stalk_of_ringChar_eq_zero isQuasiExcellentRingStalkOfIsQuasiExcellent localLogResolutionOfRationalAlgebra X hX x h
  · exact FrobeniusFiniteLocalResolution.localLogResolution_stalk_of_isFrobeniusFinite (localLogResolutionOfRegularFormalFibersPosResidueChar_of_componentLogResolution componentLogResolutionEqualChar componentLogResolutionMixedChar) X hX x (hF x hx) h

theorem strictLogResolutionOfPosCharFFiniteBoundary : StrictLogResolutionOfPosCharFFiniteBoundary.{u} := by
  intro X _ hX hR B hS hB hc hF
  exact InvertibleOnStrictNormalCrossings.hasStrictLogResolutionOfInvertibleOnStrictNormalCrossings X hX B (hasLogResolutionInvertibleOnStrictNormalCrossingsOfLocal X hX hR B hS hB fun x hx =>
    FrobeniusFiniteLocalResolution.localLogResolution_stalk_of_isFrobeniusFinite (localLogResolutionOfRegularFormalFibersPosResidueChar_of_componentLogResolution componentLogResolutionEqualChar componentLogResolutionMixedChar) X hX x (hF x hx) (hc x hx))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
