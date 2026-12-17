import Mathlib

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence

universe u

open IsLocalRing

def IsWeaklyRegularOfHeightOfListEqLength : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (xs : List R),
    (∀ x ∈ xs, x ∈ maximalIdeal R) → (Ideal.ofList xs).height = xs.length →
      RingTheory.Sequence.IsWeaklyRegular R xs

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence

end
