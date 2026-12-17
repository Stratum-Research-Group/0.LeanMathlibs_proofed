import Desingularization.SemistableReduction.ResidueCharP.Dilatations.StrataInduction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.Separation
import Desingularization.SemistableReduction.FormDescent.Dilatations.StarsOfLevelModelStrata
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.ToricRefinementStrictness
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def LevelModelPropertiesInCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → LevelModelConditions g

def StrataInductionPropertiesInCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → StrataInductionProperties g

def VerticalResolutionLemmaCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → VerticalResolutionLemma g

theorem strictnessOfToricRefinement_of_verticalResolutionLemmaCharP (ho : BasicModelPropertiesInCharP.{u}) (hLevelModelPropertiesInCharP : LevelModelPropertiesInCharP.{u}) (hStrataInductionPropertiesInCharP : StrataInductionPropertiesInCharP.{u}) (hLS : VerticalResolutionLemmaCharP.{u}) : StrictnessOfToricRefinement.{u} :=
  strictnessOfToricRefinement_of_starOfGoodLocusModel ho (fun p _ kk _ _ _ g rft => (hStrataInductionPropertiesInCharP p kk g rft).s1) (fun p _ kk _ _ _ g rft => (hStrataInductionPropertiesInCharP p kk g rft).gmod0)
    (fun p _ kk _ _ _ g hA rft => extendLogSmoothBelowStratum_of_separationExists (hStrataInductionPropertiesInCharP p kk g rft).sep (hLS p kk g hA rft) (hStrataInductionPropertiesInCharP p kk g rft).glue)
    (fun p _ kk _ _ _ g rft =>
      have l := hStrataInductionPropertiesInCharP p kk g rft
      have a := hLevelModelPropertiesInCharP p kk g rft
      have o := ho p kk g rft
      starOfGoodLocusModel_of_levelModel_of_stratum g a.up a.good a.tower l.strat l.cl l.gup l.nm l.pos l.seeGood o.seeCalc o.model o.tubeTopology)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
