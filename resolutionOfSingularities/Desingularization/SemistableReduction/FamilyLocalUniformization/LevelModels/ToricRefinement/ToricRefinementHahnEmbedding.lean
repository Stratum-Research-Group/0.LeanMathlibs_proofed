import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.LocalCubeRefinement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.FrameTheorem
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.LocalUniformizationTorusInvariant
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem toricRefinement_of_exists_algClosed_isHahnEmbedding
    (hInh : ∀ {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (p : ℕ) [Fact p.Prime] [CharP kk p],
      ∃ (κ : Type u) (_ : Field κ) (_ : Algebra kk κ) (_ : IsAlgClosed κ) (_ : Algebra g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)),
        ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ ∧ _root_.Desingularization.SemistableReduction.LevelSubrings.IsHahnEmbedding g κ)
    (hBig : _root_.Desingularization.SemistableReduction.LevelSubrings.HahnFieldIsAmbient.{u}) (hE : Desingularization.SemistableReduction.LevelSubrings.ExistsIsometricEmbeddingHahn.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ToricRefinementImplication.{u} := by
  intro p _ kk _ _ _ g rft _ _ _ _
  obtain ⟨κ, _, _, _, _, hrk, hH⟩ := hInh g p
  have hO : Desingularization.SemistableReduction.LevelSubrings.IsAmbientField g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := hBig kk g κ p hrk hH
  have := hO.algc
  have hEm : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := hE kk g κ p hrk hH
  have hw : (Desingularization.SemistableReduction.LevelSubrings.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)).comap (algebraMap g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) = g.vE :=
    Valuation.ext fun c => NNReal.eq (hO.compat c)
  have hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.LevelSubrings.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)).comap (algebraMap g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ))) := by
    rw [hw]; exact g.ground
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE :=
    @Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.toricRefinement_of_normalizationIsFG g.Eb _ g.vE _ _ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) _ _ _ _ hEm hG rft
  exact @h1

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
