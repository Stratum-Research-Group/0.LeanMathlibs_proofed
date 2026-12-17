import Mathlib
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

def FlatUnramifiedOfEssEtaleLocal : Prop :=
  ∀ (S R : Type u) [CommRing S] [CommRing R] [IsLocalRing S] [IsLocalRing R] [Algebra S R]
    [IsLocalHom (algebraMap S R)], Algebra.EssentiallyEtale S R →
      Module.Flat S R ∧ (maximalIdeal S).map (algebraMap S R) = maximalIdeal R ∧
        Algebra.IsAlgebraic (ResidueField S) (ResidueField R)

end Foliation.Curves.LocalToGlobal
