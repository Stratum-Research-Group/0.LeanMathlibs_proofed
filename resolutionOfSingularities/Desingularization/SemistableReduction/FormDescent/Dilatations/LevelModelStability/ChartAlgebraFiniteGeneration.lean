import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartAlgebraFiniteness
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.InfSubmoduleApproximation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
noncomputable section

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.BlowupChartAlgebra

universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem adjoin_union_finite_fg {A : Subalgebra vk.integer K} (hA : A.FG) {T : Set K} (hT : T.Finite) :
    (Algebra.adjoin vk.integer ((A : Set K) ∪ T)).FG := by
  obtain ⟨s, hs, hsA⟩ := Subalgebra.fg_def.1 hA
  refine Subalgebra.fg_def.2 ⟨s ∪ T, hs.union hT, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro z hz
      have hzA : z ∈ A := by
        rw [← hsA]
        exact Algebra.subset_adjoin hz
      exact Algebra.subset_adjoin (Or.inl hzA)
    · intro z hz
      exact Algebra.subset_adjoin (Or.inr hz)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro z hz
      rw [SetLike.mem_coe, ← hsA] at hz
      exact Algebra.adjoin_mono Set.subset_union_left hz
    · intro z hz
      exact Algebra.subset_adjoin (Or.inr hz)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.BlowupChartAlgebra
