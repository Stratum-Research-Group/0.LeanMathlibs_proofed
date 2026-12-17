import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureOfIdealNormEq
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties
universe u
variable (k : Type u) [Field k]

theorem integralClosureEqOfNormEq (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupProperties k) (hPt : SeminormPointProperties k) : BallPresentations.IntegralClosureEqOfNormEq k :=
  fun _ _ _ _ _ _ _ _ _ hW hA hIi hJi hn => integralClosure_eq_of_idealNorm_eq hB hV hI hIc hVT hN hN2 hPt hW hA hIi hJi hn

end Desingularization.SemistableReduction.BirationalAlgebra
