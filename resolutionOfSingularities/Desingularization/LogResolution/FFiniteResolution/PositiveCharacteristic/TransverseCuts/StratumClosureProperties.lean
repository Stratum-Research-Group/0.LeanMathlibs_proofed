import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TransverseCut
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

universe u

theorem stratumClosureProperties_of_strictlyStableIdealProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hS : RegularParameterProperties k) (hSt : StrictlyStableIdealProperties k) : StratumClosureProperties k := by
  intro A φ N E ξ r hP hξ hr
  obtain ⟨hsst, hst⟩ := isStrictlyStable_and_isStable_closureIdeal hB hV hI hS hSt A hP hξ hr
  obtain ⟨C2, β, hsnc2, hc2, hCr, -, -⟩ := exists_logCoordinates_of_isStratumGenericPoint hB hV hI hS A hP hξ
  refine ⟨ne_top_of_logCoordinates hS hV A hξ.1 C2 hsnc2 ⟨0, by omega⟩, hsst, hst, ?_, exists_transverseCutWithBoundaryIdeals hB hV hI hS A hP hξ⟩
  intro R hR hsR
  exact isMonomialIdeal_closureIdeal hB hV hI hS A hξ.1 C2 hsnc2 hc2 hR hsR

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
