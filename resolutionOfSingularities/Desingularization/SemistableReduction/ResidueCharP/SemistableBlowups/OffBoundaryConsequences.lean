import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.SemistableCoordinatesOffBoundary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.FieldSubalgebraReduction
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] (g : RankOneBase kk)

theorem jacobianCriterionOffBoundary_of_specLocalization (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE :=
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.jacobianCut_of_field g.vE hBo (ChartAxioms.subalgebraSpectrumProperties g.Eb) (ChartAxioms.jacobianCriterionIffCut g.Eb)

theorem semistableCoordinatesPropertiesOffBoundary_of_specLocalization (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.SemistableCoordinatesPropertiesOffBoundary g.vE :=
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.semistableCoordinatesPropertiesOffBoundary_of_sncLogCoordProperties g.vE hBo (ChartAxioms.subalgebraSpectrumProperties g.Eb) (ChartAxioms.sncLogCoordProperties g.Eb)

theorem cutConsequencesOfHorizontal_of_specLocalization (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE :=
  haveI : IsAlgClosed g.Eb := g.ground.1
  Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra.of_field_case g.vE hBo (ChartAxioms.subalgebraSpectrumProperties g.Eb) (ChartAxioms.consequencesOfCut g.Eb)

end Desingularization.SemistableReduction.LevelIdeals
