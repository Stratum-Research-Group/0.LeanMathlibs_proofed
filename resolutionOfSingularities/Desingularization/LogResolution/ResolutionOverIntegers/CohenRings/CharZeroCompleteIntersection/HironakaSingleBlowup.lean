import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.HironakaSingleBlowupOfRegularSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.SmoothOfRegular
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

theorem regularPointIsSmoothCharZero : RegularPointIsSmoothCharZero.{u} := by
  intro κ _ _ X f _ x hx
  have : LocallyOfFinitePresentation f := inferInstance
  exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.SmoothnessOfRegular.smoothOfRegularOverCharZeroField κ X f x hx

theorem hironakaSingleBlowupCharZero : HironakaSingleBlowupCharZero.{u} := hironakaSingleBlowupCharZero_of_regularPointIsSmooth regularPointIsSmoothCharZero

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero
