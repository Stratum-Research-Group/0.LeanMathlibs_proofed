import Mathlib

universe u v w

namespace Foliation.Algebra

def NoetherInvariantsFiniteType : Prop :=
  ∀ (k : Type u) (B : Type v) (G : Type w) [Field k] [CommRing B] [Algebra k B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G k B],
    Algebra.FiniteType k B →
      Algebra.FiniteType k (FixedPoints.subalgebra k B G) ∧
        Module.Finite (FixedPoints.subalgebra k B G) B

def NoetherInvariantsFiniteTypeOverNoetherian : Prop :=
  ∀ (R : Type u) (B : Type v) (G : Type w) [CommRing R] [IsNoetherianRing R] [CommRing B]
    [Algebra R B] [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G R B],
    Algebra.FiniteType R B →
      Algebra.FiniteType R (FixedPoints.subalgebra R B G) ∧
        Module.Finite (FixedPoints.subalgebra R B G) B

def InvariantsIntegrallyClosed : Prop :=
  ∀ (R : Type u) (B : Type v) (G : Type w) [CommRing R] [CommRing B] [Algebra R B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G R B],
    IsDomain B → IsIntegrallyClosed B →
      IsDomain (FixedPoints.subalgebra R B G) ∧ IsIntegrallyClosed (FixedPoints.subalgebra R B G)

end Foliation.Algebra
