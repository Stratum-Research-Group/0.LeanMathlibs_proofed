import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.HenselizationAndAbhyankar
import Desingularization.LogResolution.AbhyankarInequality.DerivationExtension
import Desingularization.LogResolution.AbhyankarInequality.CloseApproximation
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
import Desingularization.LogResolution.AbhyankarInequality.ArtinSchreierReduction
import Desingularization.LogResolution.AbhyankarInequality.ArtinSchreierTypeFourPoint
import Desingularization.LogResolution.AbhyankarInequality.ConjugateDerivation
import Desingularization.LogResolution.AbhyankarInequality.NormalClosureOfConjugates
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Mathlib
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.HenselizationAndApproximation

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem existsDerivationByCoordinate (hw : IsTrivialOn k Ω w) : ExistsDerivationByCoordinate k Ω w := existsDerivationByCoordinate_of_henselizationBasicProperties hw (henselizationBasicProperties hw)
theorem typeFourPointProperties (hw : IsTrivialOn k Ω w) : TypeFourPointProperties k Ω w := typeFourPointProperties_of_isTrivialOn hw

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem separableOfDerivationNeZero (hw : IsTrivialOn k Ω w) : SeparableOfDerivationNeZero k Ω := separableOfDerivationNeZero_of_isTrivialOn (p := p) hw
theorem henselizationEqOfCloseApprox (hw : IsTrivialOn k Ω w) : LocalMonomialization.HenselizationEqOfCloseApprox k Ω w := henselizationEqOfCloseApprox_of_isTrivialOn hw (existsDerivationByCoordinate hw) (separableOfDerivationNeZero p hw)
theorem artinSchreierTypeFourPoint (hw : IsTrivialOn k Ω w) : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p :=
  artinSchreierTypeFourPoint_of_isTrivialOn hw (henselizationBasicProperties hw) (henselNewtonOneVariable p hw) (typeFourPointProperties hw) (artinSchreierReduction_of_prime p) (henselizationEqOfCloseApprox p hw)

end Desingularization.LogResolution.Henselization.HenselizationAndApproximation
