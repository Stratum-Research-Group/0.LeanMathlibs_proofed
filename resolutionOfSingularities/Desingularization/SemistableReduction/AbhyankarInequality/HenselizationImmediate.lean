import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.Henselization
import Desingularization.SemistableReduction.AbhyankarInequality.NewtonPolygonRootCount
import Desingularization.SemistableReduction.AbhyankarInequality.IntegralOverClosure
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions

theorem henselizationIsImmediateIdempotent_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOnBase k Ω w) : HenselizationIsImmediateIdempotent k Ω w :=
  HenselizationClosureDistance.henselizationIsImmediateIdempotent w

theorem newtonPolygonRootCount_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOnBase k Ω w) : NewtonPolygonRootCount Ω w :=
  HenselizationClosureDistance.newtonPolygonRootCount w

theorem memClosureOfIntegralOverClosure_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOnBase k Ω w) : MemClosureOfIntegralOverClosure k Ω w :=
  HenselizationClosureDistance.memClosureOfIntegralOverClosure w

end Desingularization.SemistableReduction.ImmediateExtensions
