import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealNormEquality
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
universe u
variable (k : Type u) [Field k]

theorem integralClosureEqOfNormEq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) (hPt : ValuativePointProperties k) : GlobalPresentations.IntegralClosureEqOfNormEq k :=
  fun _ _ _ _ _ _ _ _ _ hW hA hIi hJi hn => integralClosureIdeal_eq_and_normalizedBlowup_eq_of_idealNorm_eq hB hV hI hIc hVT hN hN2 hPt hW hA hIi hJi hn

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
