import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StrataClosureIdeal
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

universe u

theorem strataFiniteness_of_strictlyStableIdealProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hK : KrullProperty k) (hS : RegularParameterProperties k) (hSt : StrictlyStableIdealProperties k) : StrataFiniteness k := by
  intro A φ hφ hsncφ
  have hφI : IsCoherentIdeal A.space φ := hφ.1.1
  refine ⟨exists_isBoundaryComponentIdeals hB hV hI hS hK hSt A φ hφ hsncφ, finite_isStratumGenericPoint hB hV hI hS hK A hφI hsncφ, ?_, ?_⟩
  · intro ξ r r' h h'
    exact rank_eq_of_isStratumGenericPoint hB hV hS A h h'
  · intro R hR h1 C hsnc
    exact exists_isStratumGenericPoint_numMonomials hB hV hI hS A hφI hsncφ hR h1 C hsnc

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
