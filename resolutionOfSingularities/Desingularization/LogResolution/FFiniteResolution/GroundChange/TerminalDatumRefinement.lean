import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FiniteSpanNormEquiv
import Desingularization.LogResolution.FFiniteResolution.PBasis.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.SliceTheorem
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange

theorem terminalDatumYieldsRefinedSetting (p : ℕ) [Fact p.Prime] : TerminalDatumYieldsRefinedSetting.{u} p :=
  terminalDatumYieldsRefinedSetting_of_pDegree p (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p)
    finiteSpanNormEquivClosed

theorem reduceTrdegOfPosCorank_of_polynomialFamilyExists (p : ℕ) [Fact p.Prime] (hB : PolynomialFamilyExists.{u} p) :
    Desingularization.LogResolution.ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => Desingularization.LogResolution.ThickLocalUniformization.ReduceTrdegOfPosCorank p Ω w :=
  reduceTrdegOfPosCorank_of_groundChangeThick p (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableDenseModel.existsNormalizedGroundChangeThick p)
    (terminalDatumExists_of_sliceTheorem p hB (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.sliceTheorem p))
    (terminalDatumYieldsRefinedSetting p) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableDenseModel.monomialChartUniformization_descends_of_thickGroundChange p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange
