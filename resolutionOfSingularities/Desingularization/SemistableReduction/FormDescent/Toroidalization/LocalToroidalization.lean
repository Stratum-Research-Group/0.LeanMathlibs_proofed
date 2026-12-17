import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.LocalToroidalization
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.BoundedNonunits
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.LevelSubrings (NormalizationIsFG HasBoundedNonunitsAndRankOneGenerizations FieldExtensionProperty FieldExtensionPropertyPosChar)

def ToroidalizationOfLocalInputs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → HasBoundedNonunitsAndRankOneGenerizations g.vE →
    ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

def ToroidalizationOfResolution : Prop := Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} → ToroidalizationOfLocalInputs.{u}

def CubeSystemConditionOfLocalToroidalization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalToroidalization g → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n

def LogChartsOfLocalToroidalization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g → LocalToroidalization g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n

theorem localToroidalization_of_toroidalizationOfLocalInputs (h : ToroidalizationOfLocalInputs.{u}) {kk : Type u} [Field kk] (g : RankOneBase kk) : LocalToroidalization g := fun p _ _ _ => h p kk g

theorem fieldLevel_of_localToroidalization (hToroidalization : ToroidalizationOfResolution.{u}) (hLC : CubeSystemConditionOfLocalToroidalization.{u}) (hCh : LogChartsOfLocalToroidalization.{u}) (hSt : StrictnessOfToricRefinement.{u}) (hLo : InductionInputsOfToricRefinement.{u}) (hI : RelativeResolutionByInduction.{u}) :
    RelativeExtensionOfResolution.{u} :=
  fieldLevel_of_localCubeRefinement_of_boundingIdeal (fun _ _ g => LocalToroidalization g) (fun hR _ _ _ _ _ _ g => localToroidalization_of_toroidalizationOfLocalInputs (hToroidalization hR) g) hLC hCh hSt hLo hI

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
