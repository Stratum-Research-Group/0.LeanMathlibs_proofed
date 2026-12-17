import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.AbhyankarInequality.NewtonPolygonDominantIndex
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization

theorem henselizationBasicProperties_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOn k Ω w) : HenselizationBasicProperties k Ω w :=
  HenselizationField.henselizationBasicProperties w

theorem newtonPolygonRootCount_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOn k Ω w) : NewtonPolygonRootCount Ω w :=
  HenselizationField.newtonPolygonRootCount w

end Desingularization.LogResolution.Henselization
