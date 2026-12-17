import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceOnFractions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.IntrinsicChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

theorem chartDistanceIndependent (k : Type u) [CommRing k] (hW : NearAndDistLeOfChartChangeAnyBase k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.ChartDistanceIndependent k := by
  intro K _ _ p _ π U U₀ c c₀ R hR hR₀ h1 O _ _ _ V hAC j j' j₀ j₀' τ τ' τ₀ τ₀' hj hj' hj₀ hj₀' hC hC₀
    hP hQ hSC hd
  obtain ⟨hSC', hle⟩ := hW K p π U U₀ c c₀ R hR hR₀ h1 O V hAC j j' j₀ j₀' τ τ' τ₀ τ₀'
    hj hj' hj₀ hj₀' hC₀ hP hQ hSC hd
  obtain ⟨-, hge⟩ := hW K p π U₀ U c₀ c R hR₀ hR h1 O V hAC j₀ j₀' j j' τ₀ τ₀' τ τ'
    hj₀ hj₀' hj hj' hC (ChartResidueMap.isSamePointOnFractions_symm hP) (ChartResidueMap.isSamePointOnFractions_symm hQ) hSC'
    (lt_of_le_of_lt hle hd)
  exact ⟨hSC', le_antisymm hle hge⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
