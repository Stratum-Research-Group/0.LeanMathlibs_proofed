import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ExtensionFromOpenHomogeneous
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal
universe u
variable (k : Type u) [Field k]

theorem closureExtensionOfIdeal_of_gradedSubalgebraProperties (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hVr : VarietyProperties k) : ClosureExtensionOfIdeal k := by
  intro K _ _ V W J hW hV hJ
  refine ⟨isCoherentIdeal_extendFromOpen hB hVr hV hJ W, ?_, ?_, ?_⟩
  · intro R hR
    exact extendFromOpen_eq_of_mem hB hVr hV hJ hR
  · intro π hπ hcos
    exact isCosupportedIn_extendFromOpen hB hVr hV hJ hW hπ hcos
  · intros
    first
      | (apply isHomogeneousIdeal_extendFromOpen hB hG hVr hV hJ W <;> assumption)
      | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal.isHomogeneousIdeal_extendFromOpen hB hG hVr hV hJ W ‹_› ‹_›
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
