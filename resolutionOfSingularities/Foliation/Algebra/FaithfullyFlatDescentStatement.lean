import Mathlib

universe u

namespace Foliation.Algebra

def FaithfullyFlatDescentDivisibilityIdeals : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
    [Module.FaithfullyFlat A B],
    (∀ a b : A, algebraMap A B b ∣ algebraMap A B a → b ∣ a) ∧
      ∀ I : Ideal A, (I.map (algebraMap A B)).comap (algebraMap A B) = I

end Foliation.Algebra
