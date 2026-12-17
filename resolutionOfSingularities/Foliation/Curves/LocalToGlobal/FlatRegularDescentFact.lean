import Mathlib
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

def RegularOfFlatLocalUnramified : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B],
    (maximalIdeal A).map (algebraMap A B) = maximalIdeal B → IsRegularLocalRing B → IsRegularLocalRing A

end Foliation.Curves.LocalToGlobal
