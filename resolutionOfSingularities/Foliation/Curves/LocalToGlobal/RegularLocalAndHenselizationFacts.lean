import Foliation.Curves.LocalToGlobal.HenselisationFacts

universe u

namespace Foliation.Curves.LocalToGlobal

def RegularSystemOfParametersAlgebraicIndependent : Prop :=
  ∀ (F R : Type u) [Field F] [CommRing R] [IsRegularLocalRing R] [Algebra F R] (d : ℕ) (x : Fin d → R),
    Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R → ringKrullDim R = d → AlgebraicIndependent F x

def ExistsHenselizationOfLocalRing : Prop :=
  ∀ (C : Type u) [CommRing C] [IsLocalRing C], ∃ (H : Type u) (_ : CommRing H) (_ : Algebra C H), IsHenselization C H

end Foliation.Curves.LocalToGlobal
