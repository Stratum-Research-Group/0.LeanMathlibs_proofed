import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.NormalizedBlowupUnitIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_isAffineChart_of_mem {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) {R : Subalgebra g.vE.integer K} (hR : R ∈ V) :
    ∃ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V := by
  obtain ⟨⟨sA, -, -, hch, hVeq⟩, -⟩ := hV
  have hR' := hR
  rw [hVeq] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  refine ⟨A, hch A hA, hRA, fun P hP => ?_⟩
  rw [hVeq]
  exact Set.mem_iUnion₂.2 ⟨A, hA, hP⟩

theorem isFunctionField_of_isAffineChart {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K := by
  obtain ⟨⟨t, ht⟩, hfr, -⟩ := hA
  refine ⟨t, ?_⟩
  have hle : ∀ a ∈ A, a ∈ IntermediateField.adjoin g.Eb (t : Set K) := by
    intro a ha
    rw [← ht] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
    | algebraMap r => exact (IntermediateField.adjoin g.Eb (t : Set K)).algebraMap_mem (r : g.Eb)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  exact div_mem (hle a ha) (hle b hb)

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
