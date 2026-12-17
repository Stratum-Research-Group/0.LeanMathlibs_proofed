import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.ConjugateIsometry
import Desingularization.SemistableReduction.AbhyankarInequality.CompleteClosureInCompletion
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.LocalMonomialization

theorem henselizationIsConjugateIsometric_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p]
    (hw : IsTrivialOnBase k Ω w) (hHBasic : HenselizationIsImmediateIdempotent k Ω w) : HenselizationIsConjugateIsometric k Ω w := by
  intro F E hE
  exact HenselizationCompletion.isConjugateIsometric_of_henselization_eq w E p ((hHBasic F).2.2.2 E hE).2.1

theorem conjugateIsometricHenselianAndGoesUp_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsTrivialOnBase k Ω w) : ConjugateIsometricHenselianAndGoesUp k Ω w := by
  intro F hG
  refine ⟨?_, fun L hFL hL => HenselizationCompletion.isConjugateIsometric_of_le_of_isIntegral hG hFL hL⟩
  ext a
  exact ⟨fun h => HenselizationCompletion.mem_of_mem_henselization hG h, fun h => HenselizationCompletion.mem_henselization_of_mem h⟩

end Desingularization.SemistableReduction.ImmediateExtensions
