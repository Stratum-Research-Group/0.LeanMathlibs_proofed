import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.LocalToGlobal

def RegularOfLocalIndEtaleOverRegular : Prop :=
  ∀ (P R : Type u) [CommRing P] [CommRing R] [IsRegularLocalRing P] [IsLocalRing R] [Algebra P R],
    Algebra.LocalIndEtale P R → IsRegularLocalRing R ∧ ringKrullDim R = ringKrullDim P

end Foliation.Curves.LocalToGlobal
