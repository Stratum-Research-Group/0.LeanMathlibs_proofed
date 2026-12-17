import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.NonUnitsOnColors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.not_isUnit_of_vanishes_on_colour {V : Scheme.{u}} {ι : Type} {B : ι → Set V} {x : V} {m : ι} (hm : x ∈ B m)
    {a : V.presheaf.stalk x} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour V B x m a) : ¬ IsUnit a := by
  have h := ha x (specializes_refl x) hm
  rwa [TopCat.Presheaf.stalkSpecializes_refl] at h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.NonUnitsOnColors
