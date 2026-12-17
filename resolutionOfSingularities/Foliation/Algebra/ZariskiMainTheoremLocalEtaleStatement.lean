import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Algebra

open IsLocalRing

def ZariskiMainLocalEtale : Prop :=
  ∀ (P B : Type u) [CommRing P] [CommRing B] [IsLocalRing B] [Algebra P B], EssentiallyEtale P B →
    ∀ b : B, ∃ x s : B, IsIntegral P x ∧ IsIntegral P s ∧ s ∉ maximalIdeal B ∧ b * s = x

end Foliation.Algebra
