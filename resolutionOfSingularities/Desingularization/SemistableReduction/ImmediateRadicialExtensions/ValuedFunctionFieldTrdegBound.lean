import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ValuedFunctionFieldsTrdeg
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConvergentStableFamily
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CoefficientFieldOfAlmostOrthogonalPBasis
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem AlgClosedValuedFields.existsConvergentStableFamily : ExistsConvergentStableFamily k := existsConvergentStableFamily_of_pBasis_of_taylor (AlgClosedValuedFields.existsAlmostOrthogonalPBasis p) (AlgClosedValuedFields.existsTaylorMapWithHasseBound p)

include p in
theorem AlgClosedValuedFields.forAll_existsCoefficientField : ForAllAlgClosedValued k fun Ω _ _ w => ExistsCoefficientField k Ω w := fun Ω _ _ _ w L hL =>
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω w := hL.2.1
  existsCoefficientField_of_existsAlmostOrthogonalPBasis hw (AlgClosedValuedFields.existsAlmostOrthogonalPBasis p) (ImmediateExtensions.HenselizationPropositions.derivationExtendsToSeparable hw) (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw) L hL

include p in
theorem valuedFunctionFieldsTrdegLE_of_hasPolynomialFamily (hB : HasPolynomialFamilyOfNotAbhyankar k) (n : ℕ) : HasMonomialChartUniformizationOfTrdegLE k n :=
  valuedFunctionFieldsTrdegLE_of_convergentStableFamily p (AlgClosedValuedFields.existsConvergentStableFamily p) (AlgClosedValuedFields.forAll_existsCoefficientField p) hB n

end Desingularization.SemistableReduction.AlgClosedValuedFields
