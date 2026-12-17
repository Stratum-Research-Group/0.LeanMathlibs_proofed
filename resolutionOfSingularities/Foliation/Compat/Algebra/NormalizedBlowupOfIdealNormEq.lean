import Foliation.Compat.Algebra.MemNormalizedBlowupOfIdealNormEq
import Desingularization.SemistableReduction.LogChartAlgebra.IdealNormEquality
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
namespace Foliation.Compat.Algebra
open Torification Patching HasNormalizedBlowupModelProperties
universe u
variable (k : Type u) [Field k]
theorem isOpenIn_normalizedBlowup_of_idealNorm_eq_mul (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hIc : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) (hII : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureInvariant k) (hVT : Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion k)
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) (hN2 : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties k) (hPt : Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties k) (hCG : Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties k) (hBC : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp k) : IsOpenInNormalizedBlowupOfNormEq k := by
  intro K _ _ j F W A J₁ J₂ c hW hJ1 hJ2 hc hsub hA hpc hn
  exact ⟨fun y hy =>
    mem_normalizedBlowup_of_idealNorm_eq_mul hB hV hI hIc hII hVT hN hN2 hPt hCG hBC hW hJ1 hJ2 hc hsub hA hpc hn hy, hA.2⟩
end Foliation.Compat.Algebra
