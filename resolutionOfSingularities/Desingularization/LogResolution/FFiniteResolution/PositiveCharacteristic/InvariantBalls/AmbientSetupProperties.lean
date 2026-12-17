import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CenterLocalization
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

theorem setupProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : SetupProperties k := by
  intro K _ _ j K₀ χ η A R₀ P hS
  obtain ⟨p, hp, rfl⟩ := hS.mem
  have hA : A ≤ localizationAt A p := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.le_localizationAt A p
  refine ⟨CenterLocalization.essFiniteType_of_fg_of_isFractionSubalgebra hS.fg hS.frac, CenterLocalization.isLocalSubalgebra_localizationAt hp,
    CenterLocalization.maximalIdealNormBounded_localizationAt hp hS.val hS.fg hS.cen, hA, ?_, ?_⟩
  · intro f hf
    exact (hS.cen.2 f (hA hf)).1
  · intro R hR hAR
    exact CenterLocalization.localizationAt_le_of_hasCenter hp hS.cen hR hAR

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
