import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TranslationBallOfSetup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StandardEtaleSetup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

theorem exists_torusInvariantSetup_of_le {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hW : SeparableAlgebraicityOfWords vk) (hPt : ValuationPointProperties vk) {K : Type u} [Field K] [Algebra k K]
    {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {η : SeminormPoint vk K} {A R₀ A' : Subalgebra vk.integer K}
    {P : List (LocalPresentation vk K)} (hS : TorusInvariantSetup K₀ χ η A R₀ P) (hAA : A ≤ A') (hfg : A'.FG) (hv : ∀ f ∈ A', η.v f ≤ 1) :
    ∃ R₀', TorusInvariantSetup K₀ χ η A' R₀' P := by
  obtain ⟨R₀', hmem, hcen⟩ := hPt.cen_ex (A := A') (by rw [hS.val]; exact le_top) hv
  have hdom : Dominates R₀' R₀ := dominates_of_hasCenter hB hAA hS.mem hS.cen hmem hcen
  refine ⟨R₀', ⟨hS.val, hS.nt, hS.ground, hfg, fun x => ?_, hmem, hcen, hS.vars, hS.exists_isTorusPresentation, fun p hp => ?_⟩⟩
  · obtain ⟨a, ha, b, hb, hb0, hx⟩ := hS.frac x
    exact ⟨a, hAA ha, b, hAA hb, hb0, hx⟩
  · obtain ⟨S, hSf⟩ := hS.fam p hp
    exact ⟨S, isFamilyAt_of_dominates hW hdom hSf⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StandardEtaleSetup
