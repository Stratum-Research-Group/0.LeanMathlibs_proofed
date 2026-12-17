import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogCoordNonUnitTerms
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem unitMinorAtIntegralPoint_of_logCoord_nonunits [Desingularization.PerfectBaseField kk] (hN : IsMaximalIdealOfLocalForm.{u}) (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) (hTP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique g.vE) (hA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties g.vE) (hC : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE)
    (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hST : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution g.vE) (hCut : ExistsLogCoordNonUnitTerms g) : UnitMinorAtIntegralPoint g :=
  unitRows_of_unitGoodLocus (unitRadiusIntegralPointExists_of_logCoord_nonunits hN hBo hVo hI hM hTP hA hC hK hST hCut) hBo hVo hI hM hTP hA hC hK hST

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
