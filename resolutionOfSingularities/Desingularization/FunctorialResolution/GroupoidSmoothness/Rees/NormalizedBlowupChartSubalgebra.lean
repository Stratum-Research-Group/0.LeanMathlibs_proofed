import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable def normalizedBlowupChartSubalgebra {R : Type u} [CommRing R] (𝔞 : Ideal R) (f : R) : Subalgebra R (Localization.Away f) :=
  (integralClosure (Algebra.adjoin R {x | ∃ g ∈ 𝔞, x = algebraMap R (Localization.Away f) g *
    IsLocalization.Away.invSelf f}) (Localization.Away f)).restrictScalars R

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
