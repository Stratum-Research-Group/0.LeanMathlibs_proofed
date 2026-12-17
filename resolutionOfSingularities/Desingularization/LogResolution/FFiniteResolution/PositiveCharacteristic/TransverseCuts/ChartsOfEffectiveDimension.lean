import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalPrincipalizationOrCube
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
theorem hasChartsOfEffectiveDimLE_of_chartsOfLocalPrincipalization {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ) (h : ChartsOfLocalPrincipalizationOrCube k) (hL : LocalPrincipalizationOrCube k n) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasChartsOfEffectiveDimLE k n := h n hL
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
