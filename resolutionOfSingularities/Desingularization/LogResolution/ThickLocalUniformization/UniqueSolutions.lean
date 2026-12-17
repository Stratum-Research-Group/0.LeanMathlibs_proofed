import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueGaussTuple
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization

theorem hasUniqueSolutions {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] (κ : Subfield Ω) : HasUniqueSolutions κ :=
  fun _ _ _ _ P π hπ => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ

end Desingularization.LogResolution.ThickLocalUniformization
