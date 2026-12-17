import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharAmbientFields
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.GroundProperties
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionBase
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharGround
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace MixedCharHahnEmbedding

theorem mixedCharResolutionImpliesGroundChart_of_inductionStep (hs : CorankInductionStepAtMixedCharGrounds.{u}) (hLv : HasFormDescentProperties.{u}) : MixedCharResolutionImpliesGroundChartTheorem.{u} := by
  intro hR p _ kk _ _ _ g _
  obtain ⟨e, κ, _, _, _, _, _, _, _, _, he, hrk, hH⟩ := mixedCharAmbientFields_exist_of_hahnEmbedding infiniteTrdegAlgClosedExtension_exists mixedCharHahnField_exists mixedCharHahnEmbedding_exists kk g p
  have hO : IsAmbientFieldOfGround g (TeichmullerExpansion.TeichmullerSeries p e κ) := mixedCharAmbientFields_satisfyAxioms kk g p e κ he hrk hH
  have hEL := localUniformization_of_mixedCharResolution hR p Fact.out g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ) (Desingularization.SemistableReduction.LevelSubrings.normValuation _)
    (normValuation_natCast_lt_one g (TeichmullerExpansion.TeichmullerSeries p e κ) hO p) hO.algc hO.cpl
  intro rft
  have hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE := algebraFamilyMonoidHypotheses_of_isAlgClosed g rft (hLv p kk g rft)
  have hDiv := divisorOfMonomialIsMonomial_of_isAmbientFieldOfGround g (TeichmullerExpansion.TeichmullerSeries p e κ) hO hE
  haveI : MixedCharGround g := ⟨inferInstance, hE⟩
  exact hasChartsAfterGaussExtensionOfHypotheses_of_isAmbientFieldOfGround g (TeichmullerExpansion.TeichmullerSeries p e κ) p hEL hO (embedsIntoMixedCharAmbientFields kk g p e κ he hrk hH)
    (corankInductionBase_of_isAmbientFieldOfGround g (TeichmullerExpansion.TeichmullerSeries p e κ) hO hDiv)
    (hs kk g p e κ he hrk hH) (hLv p kk g rft).levEx hDiv rft

end MixedCharHahnEmbedding
end Desingularization.SemistableReduction.LevelIdeals
