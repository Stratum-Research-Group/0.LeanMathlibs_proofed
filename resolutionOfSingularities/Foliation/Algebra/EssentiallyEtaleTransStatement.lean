import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Algebra

def EssentiallyEtaleTrans : Prop :=
  ∀ (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower A B C], EssentiallyEtale A B → EssentiallyEtale B C → EssentiallyEtale A C

end Foliation.Algebra
