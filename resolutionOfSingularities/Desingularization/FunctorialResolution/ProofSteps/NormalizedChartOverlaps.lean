import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
universe u

namespace Desingularization.FunctorialResolution.ProofSteps

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

def NormalizedChartsAgreeOnOverlaps : Prop :=
  ∀ (R₀ : Type u) [CommRing R₀] (I : Ideal R₀) (f f' : R₀), f ∈ I → f' ∈ I →
    ∀ (x : normalizedBlowupChartSubalgebra I f) (x' : normalizedBlowupChartSubalgebra I f'),
      (x : Localization.Away f) = algebraMap R₀ _ f' * IsLocalization.Away.invSelf f →
      (x' : Localization.Away f') = algebraMap R₀ _ f * IsLocalization.Away.invSelf f' →
      Nonempty (Localization.Away x ≃ₐ[R₀] Localization.Away x')

end Desingularization.FunctorialResolution.ProofSteps
