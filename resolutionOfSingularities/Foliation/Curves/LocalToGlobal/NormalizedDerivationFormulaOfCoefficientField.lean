import Foliation.Curves.LocalToGlobal.NormalizedDerivationFormula
import Foliation.Curves.LocalToGlobal.ResidueDerivationConnection
import Foliation.Curves.LocalToGlobal.StrictHenselDerivationBasis
import Foliation.Curves.LocalToGlobal.TowerDerivationChartExponent
import Foliation.Curves.LocalToGlobal.PassingDown

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem residueDerivationExtension_of_coefficientFieldLifts (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hCh : Ch.IsValid) (hL1 : CoefficientFieldLifts S) :
    ResidueDerivationExtension S Ch :=
  residueDerivationExtension_of_dualDerivationsExist S Ch hS hCh hL1 (dualDerivationsExist S hS hL1)

theorem principalPartApproximation_of_chartScaledHenselizationIsRegular (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hCh : Ch.IsValid) (hL1 : CoefficientFieldLifts S)
    (hD5 : ChartScaledHenselizationIsRegular S) (h7 : Local.Derivations.ChartRingsRegularHenselisation S.residueField S.frame) (h10 : Local.Derivations.ChartDerivationLatticeBasis S.residueField S.frame) : PrincipalPartApproximation S Ch :=
  principalPartApproximation_of_dualDerivationsExist S Ch hS hCh hL1 (scaledHenselizationPassesDown_of_coefficientFieldLifts hS hL1) (towerDerivationsBoundedOnCharts S hS h10) hD5 (dualDerivationsExist S hS hL1) h7

end Foliation.Curves.LocalToGlobal
