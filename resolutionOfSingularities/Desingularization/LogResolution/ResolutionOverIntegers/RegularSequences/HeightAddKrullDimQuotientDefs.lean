import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence

universe u

def HeightAddKrullDimQuotientEqKrullDim : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A] (p : PrimeSpectrum A),
    (p.asIdeal.height : WithBot ℕ∞) + ringKrullDim (A ⧸ p.asIdeal) = ringKrullDim A

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence
