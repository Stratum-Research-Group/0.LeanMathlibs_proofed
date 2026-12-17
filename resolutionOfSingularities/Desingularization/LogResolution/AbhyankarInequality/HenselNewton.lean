import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.MonicRootApproximation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.Henselization.HenselLemma

theorem henselNewtonOneVariable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsTrivialOn k Ω w)
    (hHBasic : HenselizationBasicProperties k Ω w) (hNP : NewtonPolygonRootCount Ω w) (hHIso : HenselizationHasIsometricConjugates k Ω w) : HenselNewtonOneVariable k Ω w :=
  ⟨fun F G θ₀ hG hθ₀ hw0 hlt => exists_root_mem_henselization hHBasic hNP hHIso F G θ₀ hG hθ₀ hw0 hlt,
    fun G θ θ' hG hθ h0 h0' hlt => root_unique_of_sub_lt G θ θ' hG hθ h0 h0' hlt⟩

end Desingularization.LogResolution.Henselization
