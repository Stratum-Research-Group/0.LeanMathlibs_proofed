import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharParameters
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharGround
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.MixedCharHahnFields

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords Desingularization.SemistableReduction.LevelIdeals

abbrev IsCompatibleHahnEmbedding {kk : Type u} [Field kk] (g : RankOneBase kk) (κ : Type u) [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [Algebra g.Eb (OfResidueField κ)] : Prop :=
  IsMixedCharHahnEmbedding g (TeichmullerSeries.Parameters.p κ) (TeichmullerSeries.Parameters.e κ) κ

def ForallHahnEmbeddingOfInfiniteTranscendence (X : ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (κ : Type u) [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [Algebra g.Eb (OfResidueField κ)] (_ : ℕ), Prop) :
    Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [MixedCharGround g] (κ : Type u) [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [IsAlgClosed κ]
    [Algebra g.Eb (OfResidueField κ)] (p : ℕ) [Fact p.Prime] [CharP kk p],
    ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ → IsCompatibleHahnEmbedding g κ → X kk g κ p

def HahnFieldIsUniversalDomain : Prop := ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ g κ _ _ _ _ _ => IsAmbientFieldOfGround g (OfResidueField κ)

end Desingularization.SemistableReduction.MixedCharHahnFields
