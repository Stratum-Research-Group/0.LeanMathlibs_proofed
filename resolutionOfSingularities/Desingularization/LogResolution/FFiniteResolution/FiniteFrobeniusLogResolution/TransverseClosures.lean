import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryVariety
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SncTransverseResolution
import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularParametersOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealBoundedCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupValuativeSpace
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ToricPrincipalization
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

namespace ListProductIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCenter_of_dominates {w : GlobalPresentations.SeminormPoint k K} {R S : Subalgebra k K} (hw : w.HasCenterOn S) (hd : Dominates S R) :
    w.HasCenterOn R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hw.2 f (hd.1 hf)
  refine ⟨h1, h2.trans ?_⟩
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    exact (hd.2 ⟨hf, hn⟩).2

end ListProductIdeals

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
