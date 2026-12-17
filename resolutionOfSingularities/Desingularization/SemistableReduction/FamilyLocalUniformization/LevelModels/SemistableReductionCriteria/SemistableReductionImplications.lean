import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Desingularization.SemistableReduction.StrictSemistability.StrictlySemistableModels
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

instance ValuedGround.instFamilyIsAlgClosedCarrier {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : IsAlgClosed g.Eb := g.ground.1

def GroundExtensionProperty {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop := ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExtensionPropertyOfDimLe g.vE n

def FieldExtensionPropertyPosChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p], Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk

def ExistsSemistableRefinementOfToroidalReduction : Prop :=
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman → ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g

def GroundExtensionPropertyOfFieldExtensionProperty : Prop :=
  Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExtensionProperty g

def ExistsLogCoordinateBlowupOfExtensionProperty : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExtensionProperty g → Desingularization.SemistableReduction.LevelSubrings.ExistsLogCoordinateBlowup g

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
