import Mathlib
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PthPowerSpan

def TaylorSeriesRing (n : ℕ) (K : Type u) [Field K] : Type u := MvPowerSeries (Fin n) K

noncomputable instance instCommRingTaylorSeriesRing (n : ℕ) (K : Type u) [Field K] : CommRing (TaylorSeriesRing n K) :=
  inferInstanceAs (CommRing (MvPowerSeries (Fin n) K))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PthPowerSpan
