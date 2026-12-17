import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableBlowupDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Mathlib
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def RelativeExtensionForAllFrames {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop := ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExtensionPropertyOfDimLe g.vE n

def ValuationConditionOfResolution : Prop :=
  Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} → ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE

def SemistableRefinementOfMonomialization : Prop :=
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman → ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g

def RelativeExtensionOfResolution : Prop :=
  Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} → ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g → RelativeExtensionForAllFrames g

def ExistsGoodNormalizedBlowupOfRelativeExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → RelativeExtensionForAllFrames g → ExistsGoodNormalizedBlowup g

def ExistsSemistableBlowupFormOfGoodBlowup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsGoodNormalizedBlowup g → ExistsSemistableMonomialRefinement g → ExistsSemistableBlowupForm g

def SemistableBlowupDescendsToFracField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableBlowupForm g → ExistsRegularSemistableBlowupOverFracField g

def SemistableReductionOfBlowupOverFracField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsRegularSemistableBlowupOverFracField g → Desingularization.SemistableReduction.KnudsenMumfordWaterman.HasSemistableReduction O

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
