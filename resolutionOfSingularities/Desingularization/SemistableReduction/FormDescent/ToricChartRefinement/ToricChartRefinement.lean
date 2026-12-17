import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ValuationTowerLemmas
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharResolutionReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalUniformizationTorusInvariant
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.GroundChartTheorem
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionOfResidueChar
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionDefs
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.LevelSubrings (normValuation)

theorem toricChartRefinement_of_embedsIntoAmbientFields (hEx : AmbientFieldsExist.{u}) (hBig : AmbientFieldsSatisfyAxioms.{u}) (hE : EmbedsIntoAmbientFields.{u}) : ToricRefinementOfLocalChartInputs.{u} := by
  intro p _ kk _ _ _ g rft _ _ _ _
  obtain ⟨Ω, _, _, _, h⟩ := exists_ambientField_forall_statement hEx kk g p
  have hO : IsAmbientFieldOfGround g Ω := h _ hBig
  have := hO.algc
  have hEm : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE Ω := h _ hE
  have hw : (normValuation Ω).comap (algebraMap g.Eb Ω) = g.vE :=
    Valuation.ext fun c => NNReal.eq (hO.compat c)
  have hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap g.Eb Ω)) := by
    rw [hw]
    exact g.ground
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE :=
    @Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.toricRefinement_of_normalizationIsFG g.Eb _ g.vE _ _ Ω _ _ _ _ hEm hG rft
  exact @h1

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
