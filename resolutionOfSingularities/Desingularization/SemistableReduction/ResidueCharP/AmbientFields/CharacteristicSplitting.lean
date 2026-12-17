import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.GroundChartTheorem
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInduction
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.HahnEmbeddingExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

def MixedCharAmbientFieldsSatisfyAxioms : Prop := ForallMixedCharAmbientField.{u} fun _ _ g Ω _ _ _ _ => IsAmbientFieldOfGround g Ω

def EmbedsIntoMixedCharAmbientFields : Prop := ForallMixedCharAmbientField.{u} fun _ _ g Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE Ω

def GroundChartTheoremAtCharZeroGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE →
    ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

def MixedCharResolutionImpliesGroundChartTheorem : Prop := Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsMixedChar.{u} → GroundChartTheoremAtCharZeroGrounds.{u}

def MixedCharResolutionImpliesLocalUniformization : Prop :=
  Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsMixedChar.{u} → ∀ p : ℕ, p.Prime → ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [CharZero k] (w : Valuation Ω ℝ≥0),
    w (p : Ω) < 1 → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.IsCompleteValuation w → Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.HasMonomialLocalUniformizationOnSubfields k Ω w

theorem localUniformization_of_mixedCharResolution : MixedCharResolutionImpliesLocalUniformization.{u} := by
  intro hR p hp k Ω _ _ _ _ w hc _ _ K hK
  have : Fact p.Prime := ⟨hp⟩
  have hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) := hK.2.1
  have hp1 : (w.comap (algebraMap k Ω)) (p : k) < 1 := by
    rw [Valuation.comap_apply, map_natCast]; exact hc
  exact Desingularization.SemistableReduction.LevelSubrings.hasMonomialLocalUniformization_of_monomialDenominators (Desingularization.SemistableReduction.LevelSubrings.affineRingDescendsToIntermediateField k Ω w)
    (Desingularization.SemistableReduction.LevelSubrings.chartLiftsToAmbient_of_centerGenerated_residueSeparable (Desingularization.SemistableReduction.LevelSubrings.chartCenterGeneratedByCoordinates k Ω w) (Desingularization.SemistableReduction.LevelSubrings.chartResidueSeparable k Ω w) (Desingularization.SemistableReduction.LevelSubrings.chartRingIsLocalizationOfFG k Ω w) (Desingularization.SemistableReduction.LevelSubrings.chartDimensionsEqInvariants k Ω w)) K hK
    (hR p k (w.comap (algebraMap k Ω)) hG hp1 K (Desingularization.restrict w K) ⟨hK.1, fun a => rfl⟩)

def EqualCharAmbientFieldsSatisfyAxioms : Prop := ForallEqualCharAmbientField.{u} fun _ _ g Ω _ _ _ _ => IsAmbientFieldOfGround g Ω

def EmbedsIntoEqualCharAmbientFields : Prop := ForallEqualCharAmbientField.{u} fun _ _ g Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE Ω

def GroundChartTheoremAtCharPGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) [CharP g.Eb p],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE →
    ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

def EqualCharResolutionImpliesGroundChartTheorem : Prop := Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → GroundChartTheoremAtCharPGrounds.{u}

end Desingularization.SemistableReduction.LevelIdeals
