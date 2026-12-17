import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def FunctionFieldForm.constants {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : Set L.formField :=
  {y | ∃ e ∈ L.E, L.incl y = algebraMap g.Eb K e}

def ConstantsEtaleOverLine : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (Sg : Finset L.formField),
    (∀ y ∈ Sg, y ∈ L.constants) →
    ∃ (x : L.formField) (C₁ : Subalgebra kk L.formField), C₁.FG ∧ (∀ y ∈ C₁, y ∈ L.constants) ∧ (∀ y ∈ Sg, y ∈ C₁) ∧
      (∀ y ∈ L.constants, ∃ a ∈ C₁, ∃ b ∈ C₁, b ≠ 0 ∧ y = a / b) ∧ Transcendental kk x ∧
      ∃ h : Algebra.adjoin kk {x} ≤ C₁, (Subalgebra.inclusion h).toRingHom.Etale

end Desingularization.SemistableReduction.LevelSubrings
