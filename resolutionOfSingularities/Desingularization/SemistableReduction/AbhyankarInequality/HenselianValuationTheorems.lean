import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.AbhyankarInequality
import Desingularization.SemistableReduction.AbhyankarInequality.AlgClosedEmbedding
import Desingularization.SemistableReduction.AbhyankarInequality.SemilinearFieldMaps
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationInduction
import Desingularization.SemistableReduction.AbhyankarInequality.FrobeniusApproximation
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianRootGenerator
import Desingularization.SemistableReduction.AbhyankarInequality.HenselizationImmediate
import Desingularization.SemistableReduction.AbhyankarInequality.NewtonHensel
import Desingularization.SemistableReduction.AbhyankarInequality.HenselizationConjugateIsometry
import Desingularization.SemistableReduction.AbhyankarInequality.RationalRankResidueTrdeg
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationPropositions

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem henselizationIsImmediateIdempotent (hw : IsTrivialOnBase k Ω w) : HenselizationIsImmediateIdempotent k Ω w := henselizationIsImmediateIdempotent_of_isTrivialOnBase hw
theorem newtonPolygonRootCount (hw : IsTrivialOnBase k Ω w) : NewtonPolygonRootCount Ω w := newtonPolygonRootCount_of_isTrivialOnBase hw
theorem memClosureOfIntegralOverClosure (hw : IsTrivialOnBase k Ω w) : MemClosureOfIntegralOverClosure k Ω w := memClosureOfIntegralOverClosure_of_isTrivialOnBase hw
theorem abhyankarInequality (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.AbhyankarInequality k Ω w := abhyankarInequality_of_isTrivialOnBase hw
theorem ratRankResTrdegImmediateAndMonotone (hw : IsTrivialOnBase k Ω w) : RatRankResTrdegImmediateAndMonotone k Ω w := ratRankResTrdegImmediateAndMonotone_of_abhyankarInequality hw (abhyankarInequality hw)
theorem conjugateIsometricHenselianAndGoesUp (hw : IsTrivialOnBase k Ω w) : ConjugateIsometricHenselianAndGoesUp k Ω w := conjugateIsometricHenselianAndGoesUp_of_isTrivialOnBase hw
theorem krasnerLemma (hw : IsTrivialOnBase k Ω w) : KrasnerLemma k Ω w := krasnerLemma_of_isTrivialOnBase hw
theorem existsHenselianRootGenerator (hw : IsTrivialOnBase k Ω w) : ExistsHenselianRootGenerator k Ω w := existsHenselianRootGenerator_of_isTrivialOnBase hw (henselizationIsImmediateIdempotent hw)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem henselizationIsConjugateIsometric (hw : IsTrivialOnBase k Ω w) : HenselizationIsConjugateIsometric k Ω w := henselizationIsConjugateIsometric_of_isTrivialOnBase (p := p) hw (henselizationIsImmediateIdempotent hw)
theorem separableGeneratorApproxFromBase (hw : IsTrivialOnBase k Ω w) : SeparableGeneratorApproxFromBase k Ω w :=
  separableGeneratorApproxFromBase_of_isTrivialOnBase hw (henselizationIsImmediateIdempotent hw) (henselizationIsConjugateIsometric p hw) (conjugateIsometricHenselianAndGoesUp hw)
theorem newtonHenselPolynomial (hw : IsTrivialOnBase k Ω w) : NewtonHenselPolynomial k Ω w :=
  newtonHenselPolynomial_of_isTrivialOnBase hw (henselizationIsImmediateIdempotent hw) (newtonPolygonRootCount hw) (henselizationIsConjugateIsometric p hw)
theorem memHenselizationOfFinitelyGenerated (hw : IsTrivialOnBase k Ω w) : MemHenselizationOfFinitelyGenerated k Ω w :=
  memHenselizationOfFinitelyGenerated_of_isTrivialOnBase hw (henselizationIsImmediateIdempotent hw) (newtonHenselPolynomial p hw)
theorem henselizationProperties (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.HenselizationProperties k Ω w :=
  henselizationProperties_of_isTrivialOnBase hw (henselizationIsImmediateIdempotent hw) (newtonHenselPolynomial p hw) (henselizationIsConjugateIsometric p hw) (conjugateIsometricHenselianAndGoesUp hw)
theorem frobeniusApproxOfStableDiscs (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.FrobeniusApproxOfStableDiscs k Ω w p := frobeniusApproxOfStableDiscs_of_isTrivialOnBase hw
theorem infDistLeRootOfPPowApprox (hw : IsTrivialOnBase k Ω w) : InfDistLeRootOfPPowApprox k Ω w p := infDistLeRootOfPPowApprox_of_isTrivialOnBase hw
theorem pPowApproxFarFromPPowers (hw : IsTrivialOnBase k Ω w) : PPowApproxFarFromPPowers k Ω w p := pPowApproxFarFromPPowers_of_isTrivialOnBase hw
theorem pthRootInfDistLe (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.PthRootInfDistLe k Ω w p := pthRootInfDistLe_of_henselizationIsConjugateIsometric hw (henselizationIsImmediateIdempotent hw) (henselizationIsConjugateIsometric p hw)

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationPropositions
