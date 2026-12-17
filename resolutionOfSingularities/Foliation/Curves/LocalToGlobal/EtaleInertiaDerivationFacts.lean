import Foliation.Curves.LocalToGlobal.NonzeroDerivationExists
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts
import Foliation.Curves.LocalToGlobal.InertiaRestrictionSurjectiveProof

universe u

namespace Foliation.Curves.LocalToGlobal

theorem essEtaleLocal_reduced_nonzeroDerivation_inertiaSurj : FlatUnramifiedOfEssEtaleLocal.{u} ∧ EssEtaleOverReducedIsReduced.{u} ∧ ExistsNonzeroDerivation.{u} ∧
    InertiaRestrictionSurjective.{u} :=
  ⟨flatUnramifiedOfEssEtaleLocal, essEtaleOverReducedIsReduced, existsNonzeroDerivation, inertiaRestrictionSurjective⟩

end Foliation.Curves.LocalToGlobal
