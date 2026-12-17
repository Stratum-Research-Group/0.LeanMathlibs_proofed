import Foliation.Curves.GlobalStep.BlowupOpennessFromNorms

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Patching GlobalStep Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra
universe u
variable (k : Type u) [Field k]

theorem integralClosureEqOfNormEq_of_chartProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k) : IntegralClosureEqOfNormEq k :=
  fun _ _ _ _ _ _ _ _ _ hW hA hIi hJi hn => integralClosure_eq_and_normalizedBlowup_eq_of_idealNorm_eq hB hV hI hIc hVT hN hN2 hPt hW hA hIi hJi hn

theorem isOpenInNormalizedBlowupOfNormEq_of_chartProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k) (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k) : IsOpenInNormalizedBlowupOfNormEq k :=
  fun _ _ _ _ _ _ _ _ _ _ hW hJ1 hJ2 hc hsub hA hpc hn =>
    ⟨fun _ hy => mem_normalizedBlowup_of_idealNorm_eq_mul hB hV hI hIc hII hVT hN hN2 hPt hCG hBC hW hJ1 hJ2 hc hsub hA hpc hn hy, hA.2⟩

end Foliation.Curves.GlobalStep
