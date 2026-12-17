import Desingularization.SemistableReduction.LogChartAlgebra.ExtendByClosure
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties
universe u
variable (k : Type u) [Field k]

theorem closureExtensionProperties_of_gradingProperties (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hVr : NormalVarietyProperties k) : ClosureExtensionProperties k := by
  intro K _ _ V W J hW hV hJ
  refine ⟨isIdealSheaf_closure hB hVr hV hJ W, ?_, ?_, ?_⟩
  · intro R hR
    exact closure_apply_of_mem hB hVr hV hJ hR
  · intro π hπ hcos
    exact isCosupportedIn_extendByClosure hB hVr hV hJ hW hπ hcos
  · intros
    exact isInvariantIdeal_extendByClosure hB hG hVr hV hJ W (by assumption) (by assumption)
end Desingularization.SemistableReduction.BirationalAlgebra
