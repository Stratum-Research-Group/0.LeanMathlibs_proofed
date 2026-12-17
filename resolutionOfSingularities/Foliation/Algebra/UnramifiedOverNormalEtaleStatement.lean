import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Algebra

def UnramifiedOverNormalIsEssentiallyEtale : Prop :=
  ∀ (P A : Type u) [CommRing P] [CommRing A] [Algebra P A] [IsDomain P] [IsNoetherianRing P]
    [IsIntegrallyClosed P] [IsLocalRing P] [IsDomain A] [IsLocalRing A],
    Function.Injective (algebraMap P A) → IsLocalHom (algebraMap P A) →
      Algebra.EssFiniteType P A → Algebra.FormallyUnramified P A → EssentiallyEtale P A

end Foliation.Algebra
