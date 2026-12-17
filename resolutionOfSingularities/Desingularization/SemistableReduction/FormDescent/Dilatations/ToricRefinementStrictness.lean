import Desingularization.SemistableReduction.ResidueCharP.Dilatations.StrictResolution
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def BasicModelPropertiesInCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → BasicModelPropertiesWithCalculus g

def ExistsLevelGoodLocusCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsLevelGoodLocus g

def NormalizedBlowupIsGoodLocusModelCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → NormalizedBlowupIsGoodLocusModel g

def ExtendLogSmoothBelowStratumCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.FieldExtensionProperty kk → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExtendLogSmoothBelowStratum g

def StarOfGoodLocusModelCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → StarOfGoodLocusModel g

theorem strictnessOfToricRefinement_of_starOfGoodLocusModel (ho : BasicModelPropertiesInCharP.{u}) (h1 : ExistsLevelGoodLocusCharP.{u}) (h0 : NormalizedBlowupIsGoodLocusModelCharP.{u}) (h3 : ExtendLogSmoothBelowStratumCharP.{u}) (h4 : StarOfGoodLocusModelCharP.{u}) : StrictnessOfToricRefinement.{u} :=
  fun p _ kk _ _ _ g hA rft _ =>
    reduction_of_basicModelPropertiesWithCalculus g (ho p kk g rft) (forall_star_of_starOfGoodLocusModel (h1 p kk g rft) (h0 p kk g rft) (h3 p kk g hA rft) (h4 p kk g rft))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
