import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugatesIntegral
import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugatesComplete
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization

theorem henselizationHasIsometricConjugates_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p]
    (hw : IsTrivialOn k Ω w) (hHBasic : HenselizationBasicProperties k Ω w) : HenselizationHasIsometricConjugates k Ω w := by
  intro F E hE
  exact IsometricConjugates.hasIsometricConjugates_of_henselization_eq w E p ((hHBasic F).2.2.2 E hE).2.1

theorem isometricConjugatesHenselianUp_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsTrivialOn k Ω w) : IsometricConjugatesHenselianUp k Ω w := by
  intro F hG
  refine ⟨?_, fun L hFL hL => IsometricConjugates.hasIsometricConjugates_of_isIntegral hG hFL hL⟩
  ext a
  exact ⟨fun h => IsometricConjugates.mem_of_mem_henselization hG h, fun h => IsometricConjugates.mem_henselization_of_mem h⟩

end Desingularization.LogResolution.Henselization
