import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueLevel
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ResidueFieldAtLevel
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FunctionFieldResidueMap
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization

universe u

theorem existsStableIdealOfLevelModel_of_centerExistsUnique {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hUp : BlowupDominatesLevelModelWithUniqueCenters g) (hG : GoodOverLogChartPoints g) : ExistsStableIdealOfLevelModel g := by
  intro A ξ L 𝔍 _ _ hok hmod hone hlg
  obtain ⟨hst, hover, -⟩ := hUp A L 𝔍 hok hmod
  refine ⟨extendedIdeal L 𝔍, hst, fun R hR h1 => ?_, fun R hR hle => ?_⟩
  · have h := hone (L.restrictSubalgebra R) ⟨R, hR, rfl⟩ (isUnitIn_uniformizerForm_of_isUnitIn_uniformizer L (isUnitIn_uniformizer_of_one_mem_boundaryIdeal A hR h1))
    exact Submodule.subset_span ⟨1, h, map_one _⟩
  · obtain ⟨S, hS, hd⟩ := hover R hR
    exact hG A L 𝔍 hok hmod S hS (hlg S hS (hd.1.trans fun x hx => hle hx)) R hR hd

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
