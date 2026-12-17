import Foliation.Algebra.EssentiallyEtaleStatements
import Foliation.Algebra.EssentiallyEtaleBasic

universe u

namespace Foliation.Algebra

theorem faithfullyFlatLocalIndEtaleOverEssentiallyEtale : FaithfullyFlatLocalIndEtaleOverEssentiallyEtale.{u} := by
  intro P A R _ _ _ _ _ _ _ _ _ _ hA hR hloc
  have : Module.Flat P R := flat_of_localIndEtale hR
  have := Curves.Local.Uniformization.formallyEtale_of_essentiallyEtale hA
  have := Curves.Local.Uniformization.essFiniteType_of_essentiallyEtale hA
  have : Module.Flat A R := Algebra.FormallyUnramified.flat_of_restrictScalars P A R
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end Foliation.Algebra
