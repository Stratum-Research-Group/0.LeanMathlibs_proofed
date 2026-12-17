import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadicalInSpanIn
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

lemma isUnitIn_pow {R : Subalgebra k K} {s : K} (h : IsUnitIn R s) (n : ℕ) : IsUnitIn R (s ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  | succ n ih =>
    rw [pow_succ]
    exact ⟨mul_mem ih.1 h.1, mul_ne_zero ih.2.1 h.2.1, by rw [mul_inv]; exact mul_mem ih.2.2 h.2.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
