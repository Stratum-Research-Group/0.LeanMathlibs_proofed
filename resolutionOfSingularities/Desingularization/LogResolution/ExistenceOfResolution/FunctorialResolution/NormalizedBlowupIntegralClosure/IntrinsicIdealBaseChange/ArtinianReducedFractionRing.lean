import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.ArtinianReducedFractionRing
universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.FractionRingArtinianReduced : Prop :=
  ∀ (A : Type u) [CommRing A] [IsReduced A] [IsNoetherianRing A],
    IsArtinianRing (FractionRing A) ∧ IsReduced (FractionRing A)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.ArtinianReducedFractionRing
