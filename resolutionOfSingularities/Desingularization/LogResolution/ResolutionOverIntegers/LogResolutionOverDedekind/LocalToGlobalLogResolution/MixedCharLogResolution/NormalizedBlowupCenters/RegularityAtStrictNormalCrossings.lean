import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.RegularLocalRingCriterion
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal

variable {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

variable {r c : ℕ} (f : Fin r ⊕ Fin c → B) (hf : ∀ i, f i ∈ maximalIdeal B)
  (hspan : Ideal.span (Set.range f) = maximalIdeal B)
  (hdim : ringKrullDim B = ((r + c : ℕ) : WithBot ℕ∞))
include hf hspan hdim

theorem isRegularLocalRing : IsRegularLocalRing B := isRegularLocalRing_of_span_eq_maximalIdeal f hspan (by rw [hdim]; simp)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal
