import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
import Desingularization.SemistableReduction.AbhyankarInequality.SeparableDerivationExtension
import Desingularization.SemistableReduction.AbhyankarInequality.ApproximationStability
import Desingularization.SemistableReduction.AbhyankarInequality.Henselization
import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
import Desingularization.SemistableReduction.AbhyankarInequality.ArtinSchreierReductionAtCenter
import Desingularization.SemistableReduction.AbhyankarInequality.ArtinSchreierTypeFourPoint
import Desingularization.SemistableReduction.AbhyankarInequality.DerivationKernelField
import Desingularization.SemistableReduction.AbhyankarInequality.ConjugatesNormalClosure
import Desingularization.SemistableReduction.AbhyankarInequality.HenselizationSeparableDescent
import Desingularization.SemistableReduction.AbhyankarInequality.DualDerivationPthPowers
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationPropositions

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem derivationExtendsToSeparable (hw : IsTrivialOnBase k Ω w) : DerivationExtendsToSeparable k Ω w := derivationExtendsToSeparable_of_isTrivialOnBase hw
theorem existsBoundedDerivationOnHenselizationAdjoin (hw : IsTrivialOnBase k Ω w) : ExistsBoundedDerivationOnHenselizationAdjoin k Ω w := existsBoundedDerivationOnHenselizationAdjoin_of_isTrivialOnBase hw (henselizationIsImmediateIdempotent hw)
theorem typeFourPointApprox_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : TypeFourPointApprox k Ω w := Desingularization.SemistableReduction.ImmediateExtensions.typeFourPointApprox_of_isTrivialOnBase hw

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem separableOfDerivationNeZero_of_isTrivialOnBase (hw : IsTrivialOnBase k Ω w) : SeparableOfDerivationNeZero k Ω := Desingularization.SemistableReduction.ImmediateExtensions.separableOfDerivationNeZero_of_isTrivialOnBase (p := p) hw
theorem henselizationStableUnderApprox (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.HenselizationStableUnderApprox k Ω w := henselizationStableUnderApprox_of_bounded_derivation hw (existsBoundedDerivationOnHenselizationAdjoin hw) (separableOfDerivationNeZero_of_isTrivialOnBase p hw)
theorem artinSchreierTypeFourPoint (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p :=
  artinSchreierTypeFourPoint_of_henselizationStableUnderApprox hw (henselizationIsImmediateIdempotent hw) (newtonHenselPolynomial p hw) (typeFourPointApprox_of_isTrivialOnBase hw) (artinSchreierReductionAtCenter p) (henselizationStableUnderApprox p hw)
theorem henselizationSeparableDescent (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.HenselizationSeparableDescent k Ω w :=
  henselizationSeparableDescent_of_isTrivialOnBase hw (henselizationIsImmediateIdempotent hw) (henselizationIsConjugateIsometric p hw) (conjugateIsometricHenselianAndGoesUp hw) (memHenselizationOfFinitelyGenerated p hw)
theorem dualDerivationDetectsPthPowers_of_dualDerivationsExistUnique (hw : IsTrivialOnBase k Ω w) (h : Charts.DualDerivationsExistUnique k Ω w) : LocalMonomialization.DualDerivationDetectsPthPowers k Ω w p := dualDerivationDetectsPthPowers_of_isTrivialOnBase hw (pthRootInfDistLe p hw) h

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationPropositions
