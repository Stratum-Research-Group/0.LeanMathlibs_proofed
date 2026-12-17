import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.ChartDistanceOfMoveLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.ValuationOfUnitNearOne
section

open NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.valuation_eq_one_of_sub_one {c : O} (hc : Vp.v (c - 1) < 1) : Vp.v c = 1 := by
  have e : c = (c - 1) + 1 := by ring
  apply le_antisymm
  · rw [e]; exact (Vp.v.map_add _ _).trans (max_le (le_of_lt hc) (by rw [map_one]))
  · by_contra h
    push_neg at h
    have e1 : (1 : O) = c - (c - 1) := by ring
    have := Vp.v.map_sub c (c - 1)
    rw [← e1, map_one] at this
    exact absurd (lt_of_le_of_lt this (max_lt h hc)) (lt_irrefl _)

end

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.ValuationOfUnitNearOne
