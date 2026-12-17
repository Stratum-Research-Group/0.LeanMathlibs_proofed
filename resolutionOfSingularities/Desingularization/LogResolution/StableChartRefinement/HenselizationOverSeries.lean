import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebra
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureSubfield
open IntermediateField
universe u
namespace Desingularization.LogResolution.PushedBall
namespace CenterSubalgebra
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_henselizationOver_of_mem [CompleteSpace Ω] {F : IntermediateField k Ω} {x : Ω} (hx : x ∈ F) : x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F :=
  Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem hx

end CenterSubalgebra
end Desingularization.LogResolution.PushedBall
