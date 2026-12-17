import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
open AlgebraicGeometry IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem isSncAt_of_specializes (hS : IsSncIdealFamilyLocalization.{u}) (hL : StalkIsLocalizationOfGeneralization.{u}) (hI : StalkIdealGeneralizationEqMap.{u}) : IsSncAtOfSpecializes.{u} := by
  intro Y E ι dd t y h hy
  letI := (Y.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI := hL Y t y h
  have key := hS (Y.presheaf.stalk y) (Y.presheaf.stalk t)
    ((maximalIdeal (Y.presheaf.stalk t)).comap (Y.presheaf.stalkSpecializes h).hom) (stalkIdeal E y) ι
    (fun j => stalkIdeal (dd j) y) hy
  unfold IsSncAt
  simp only [hI Y _ t y h]
  exact key

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
