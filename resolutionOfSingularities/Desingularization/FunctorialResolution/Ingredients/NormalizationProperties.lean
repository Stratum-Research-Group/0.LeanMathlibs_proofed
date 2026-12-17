import Mathlib
universe u

namespace Desingularization.FunctorialResolution.Ingredients

def TotalFractionRingArtinianReduced : Prop :=
  ∀ (A : Type u) [CommRing A] [IsReduced A] [IsNoetherianRing A],
    IsArtinianRing (FractionRing A) ∧ IsReduced (FractionRing A)

def NormalizationFinite : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [IsReduced A] [Algebra k A]
    [Algebra.FiniteType k A], Module.Finite A (integralClosure A (FractionRing A))

def NormalizationIsNormal : Prop :=
  ∀ (A : Type u) [CommRing A] [IsReduced A] [IsNoetherianRing A] (p : Ideal (integralClosure A (FractionRing A)))
    [p.IsPrime], IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)

end Desingularization.FunctorialResolution.Ingredients
