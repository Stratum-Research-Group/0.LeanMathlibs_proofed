import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgClosedValuedFields
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CoefficientField
import Desingularization.SemistableReduction.TerminalPoints.LocalUniformizationImpliesResolution
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem valuedFunctionFieldsTrdegLE_of_convergentStableFamily (hExistsConvergentStableFamily : ExistsConvergentStableFamily k) (hCoef : ForAllAlgClosedValued k fun Ω _ _ w => ExistsCoefficientField k Ω w) (hB : HasPolynomialFamilyOfNotAbhyankar k)
    (n : ℕ) : HasMonomialChartUniformizationOfTrdegLE k n :=
  TerminalPoints.monomialChartUniformizationOfTerminalPoints k p n fun Ω _ _ _ w _ =>
    terminalPointsExist_of_hasPolynomialFamilyOfNotAbhyankar k (AlgClosedValuedFields.forAllAlgClosedValued_existsTerminalOfUnboundedDerivation p)
      (fun Ω _ _ _ w => existsTerminalOfBoundedDerivations_of_coefficientField k Ω w hExistsConvergentStableFamily (AlgClosedValuedFields.existsWeierstrassDivisor p) (hCoef Ω w) (AlgClosedValuedFields.forAllAlgClosedValued_existsFinsetDeterminingRanks Ω w))
      (hasOverconvergentFamilyOfHasPolynomialFamily_of_charP (p := p)) hB n Ω w

end Desingularization.SemistableReduction.AlgClosedValuedFields
