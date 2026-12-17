import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Algebra

def IntegralClosureFiniteCharZero : Prop :=
  ∀ (P K L : Type u) [CommRing P] [IsDomain P] [IsNoetherianRing P] [IsIntegrallyClosed P]
    [Field K] [Field L] [Algebra P K] [IsFractionRing P K] [CharZero K] [Algebra K L]
    [Algebra P L] [IsScalarTower P K L] (F : IntermediateField K L) [FiniteDimensional K F],
    Module.Finite P (integralClosureIn P F)

end Foliation.Algebra
