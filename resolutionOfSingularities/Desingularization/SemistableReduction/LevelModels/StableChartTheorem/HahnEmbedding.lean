import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

structure IsHahnEmbedding {kk : Type u} [Field kk] (g : ValuedGround kk) (κ : Type u) [Field κ] [Algebra kk κ] [Algebra g.Eb (RealHahnSeriesField κ)] : Prop where
  compat : ∀ c : g.Eb, ‖algebraMap g.Eb (RealHahnSeriesField κ) c‖ = ((g.vE c : NNReal) : ℝ)
  const : ∀ c : kk, algebraMap g.Eb (RealHahnSeriesField κ) (algebraMap kk g.Eb c) = RealHahnSeriesField.C (algebraMap kk κ c)
  coef : ∀ (c : g.Eb) (γ : ℝ), ∃ a : kk, (algebraMap g.Eb (RealHahnSeriesField κ) c).coeff γ = algebraMap kk κ a
  supp : ∀ (c : g.Eb) (γ : ℝ), (algebraMap g.Eb (RealHahnSeriesField κ) c).coeff γ ≠ 0 → ∃ q : ℚ, γ = (q : ℝ)

def ForallHahnGround (X : ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (κ : Type u) [Field κ] [Algebra kk κ] [Algebra g.Eb (RealHahnSeriesField κ)] (_ : ℕ), Prop) :
    Prop :=
  ∀ (kk : Type u) [Field kk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] (g : ValuedGround kk) (κ : Type u) [Field κ] [Algebra kk κ] [IsAlgClosed κ]
    [Algebra g.Eb (RealHahnSeriesField κ)] (p : ℕ) [Fact p.Prime] [CharP kk p],
    ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ → IsHahnEmbedding g κ → X kk g κ p

def HahnFieldIsAmbient : Prop := ForallHahnGround.{u} fun _ _ g κ _ _ _ _ => IsAmbientField g (RealHahnSeriesField κ)

end Desingularization.SemistableReduction.LevelSubrings
