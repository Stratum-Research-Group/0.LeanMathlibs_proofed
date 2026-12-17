import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.SeparableHenselizationTheorems
import Desingularization.SemistableReduction.AbhyankarInequality.MultivariateHensel
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationPropositions

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem newtonHenselSquareSystem_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : NewtonHenselSquareSystem k Ω w := Desingularization.SemistableReduction.ImmediateExtensions.newtonHenselSquareSystem_of_isTrivialOnBase hw (henselizationIsImmediateIdempotent hw)

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationPropositions
