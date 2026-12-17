import Foliation.Curves.LocalToGlobal.RegularityDescent
import Foliation.Curves.LocalToGlobal.FlatRegularDescentFact
import Foliation.Curves.Local.Uniformization.SubalgebraInterField
import Foliation.Algebra.EssentiallyEtaleBasic

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

theorem regularOfFlatLocalUnramified : RegularOfFlatLocalUnramified.{u} := by
  intro A B _ _ _ _ _ _ _ _ hm hB
  exact regularity_descends_along_flatLocalMap hm

section

theorem isRegularLocalRing_of_essentiallyEtale_of_isRegularLocalRing {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A]
    [IsRegularLocalRing B] [IsLocalHom (algebraMap A B)] (h : Algebra.EssentiallyEtale A B) :
    IsRegularLocalRing A := by
  have := Local.Uniformization.formallyEtale_of_essentiallyEtale h
  have := Local.Uniformization.essFiniteType_of_essentiallyEtale h
  have : Module.Flat A B := Algebra.flat_of_essentiallyEtale h
  exact regularity_descends_along_flatLocalMap (Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := B))

end

end Foliation.Curves.LocalToGlobal
