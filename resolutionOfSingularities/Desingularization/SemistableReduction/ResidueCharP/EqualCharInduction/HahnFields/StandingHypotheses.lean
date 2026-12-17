import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
universe u

namespace Desingularization.SemistableReduction.EqualCharHahnFields

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords Desingularization.SemistableReduction.LevelIdeals

class GroundWithCoefficientField {kk : Type u} [Field kk] (g : RankOneBase kk) where
  s : CoefficientField g
  openE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE

instance GroundWithCoefficientField.instAlgebra {kk : Type u} [Field kk] (g : RankOneBase kk) [h : GroundWithCoefficientField g] : Algebra kk g.Eb := h.s.toAlgebra

theorem GroundWithCoefficientField.algebraMap_eq_coefficientField {kk : Type u} [Field kk] (g : RankOneBase kk) [h : GroundWithCoefficientField g] :
    algebraMap kk g.Eb = h.s.s := rfl

abbrev IsCompatibleHahnEmbedding {kk : Type u} [Field kk] (g : RankOneBase kk) [h : GroundWithCoefficientField g] (κ : Type u) [Field κ] [Algebra kk κ]
    [Algebra g.Eb (RealHahnSeriesField κ)] : Prop :=
  IsHahnEmbedding g h.s κ

def ForallStandingHypotheses (X : ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) [GroundWithCoefficientField g] (κ : Type u) [Field κ] [Algebra kk κ]
    [Algebra g.Eb (RealHahnSeriesField κ)] (_ : ℕ), Prop) :
    Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [GroundWithCoefficientField g] (κ : Type u) [Field κ] [Algebra kk κ]
    [IsAlgClosed κ] [Algebra g.Eb (RealHahnSeriesField κ)] (p : ℕ) [Fact p.Prime] [CharP kk p],
    ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ → IsCompatibleHahnEmbedding g κ → X kk g κ p

def IsUniversalHahnField : Prop := ForallStandingHypotheses.{u} fun _ _ g _ κ _ _ _ _ => IsAmbientFieldOfGround g (RealHahnSeriesField κ)

end Desingularization.SemistableReduction.EqualCharHahnFields
