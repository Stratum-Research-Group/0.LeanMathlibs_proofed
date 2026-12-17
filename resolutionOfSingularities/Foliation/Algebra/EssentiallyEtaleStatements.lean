import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Algebra

open IsLocalRing

def FaithfullyFlatLocalIndEtaleOverEssentiallyEtale : Prop :=
  ∀ (P A R : Type u) [CommRing P] [CommRing A] [CommRing R] [IsLocalRing P] [IsLocalRing A]
    [IsLocalRing R] [Algebra P A] [Algebra P R] [Algebra A R] [IsScalarTower P A R],
    EssentiallyEtale P A → LocalIndEtale P R → IsLocalHom (algebraMap A R) → Module.FaithfullyFlat A R

def EssentiallyEtaleOverNormalIsNormal : Prop :=
  ∀ (P B : Type u) [CommRing P] [CommRing B] [Algebra P B] [IsDomain P] [IsNoetherianRing P]
    [IsIntegrallyClosed P] [IsDomain B], EssentiallyEtale P B → IsIntegrallyClosed B

def EssentiallyEtaleOverRegularIsRegular : Prop :=
  ∀ (P B : Type u) [CommRing P] [CommRing B] [Algebra P B] [IsRegularLocalRing P] [IsLocalRing B],
    IsLocalHom (algebraMap P B) → EssentiallyEtale P B → IsRegularLocalRing B

end Foliation.Algebra
