import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormPlusPowIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise
universe u

variable {Λ : Type u} [CommRing Λ]

theorem idealPow_eq_span_pow {K : Type u} [Field K] [Algebra Λ K] (π : IdealSheaf Λ K) (m : ℕ) {R : Subalgebra Λ K} {T : Set K}
    (h : π R = spanIn R T) : idealPow π m R = (Submodule.span R (T ^ m) : Set K) := by
  unfold idealPow
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
