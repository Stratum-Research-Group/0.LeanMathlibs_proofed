import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.AllRanks.Local.IndEtale

open Algebra

def IndEtaleCancellationLocal : Prop :=
  ∀ (P A B : Type u) [CommRing P] [CommRing A] [CommRing B] [Algebra P A] [Algebra P B] [Algebra A B]
    [IsScalarTower P A B] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [IsDomain B],
    Function.Injective (algebraMap A B) → LocalIndEtale P A → LocalIndEtale P B →
    IsLocalHom (algebraMap A B) → LocalIndEtale A B

end Foliation.AllRanks.Local.IndEtale
