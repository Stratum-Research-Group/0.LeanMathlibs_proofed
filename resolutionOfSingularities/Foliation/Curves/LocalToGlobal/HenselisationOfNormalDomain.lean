import Foliation.Curves.LocalToGlobal.HenselisationFacts

universe u

namespace Foliation.Curves.LocalToGlobal

def ExistsHenselizationOfNormalLocalDomain : Prop :=
  ∀ (k C : Type u) [Field k] [CharZero k] [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [IsLocalRing C]
    [Algebra k C],
    ∃ (H : Type u) (_ : CommRing H) (_ : Algebra C H),
      IsHenselization C H ∧ IsDomain H ∧ Algebra.IsAlgebraic C H ∧ Function.Injective (algebraMap C H) ∧
        Algebra.LocalIndEtale C H

end Foliation.Curves.LocalToGlobal
