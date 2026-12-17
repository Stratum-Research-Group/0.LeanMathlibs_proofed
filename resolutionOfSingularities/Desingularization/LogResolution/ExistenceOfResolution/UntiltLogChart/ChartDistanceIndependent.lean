import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartDistanceIndependence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.CommonPointBound
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.SamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependent
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDistanceIndependent (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartDistanceIndependent k := by
  intro K _ _ p _ π U U₀ c c₀ R hR hR₀ h1 O _ _ _ V hAC j j' j₀ j₀' τ τ' τ₀ τ₀' hj hj' hj₀ hj₀' hC hC₀
    hP hQ hSC hd
  obtain ⟨hSC', hle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.chartDist_le_of_common_point k K p π U U₀ c c₀ R hR hR₀ h1 O V hAC j j' j₀ j₀' τ τ' τ₀ τ₀'
    hj hj' hj₀ hj₀' hC₀ hP hQ hSC hd
  obtain ⟨-, hge⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.chartDist_le_of_common_point k K p π U₀ U c₀ c R hR₀ hR h1 O V hAC j₀ j₀' j j' τ₀ τ₀' τ τ'
    hj₀ hj₀' hj hj' hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.definesSamePoint_symm hP) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.definesSamePoint_symm hQ) hSC'
    (lt_of_le_of_lt hle hd)
  exact ⟨hSC', le_antisymm hle hge⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependent
