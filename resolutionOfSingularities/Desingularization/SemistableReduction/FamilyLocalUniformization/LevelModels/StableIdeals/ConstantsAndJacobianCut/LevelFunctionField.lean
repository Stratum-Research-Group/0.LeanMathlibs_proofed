import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MatchedSemistableRefinement
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem isFunctionField_of_isChart {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K]
    {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K := by
  obtain ⟨⟨t, ht⟩, hfr, -⟩ := hA
  refine ⟨t, ?_⟩
  have hsub : ∀ a ∈ A, a ∈ IntermediateField.adjoin g.Eb (t : Set K) := by
    intro a ha
    rw [← ht] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
    | algebraMap r => exact (IntermediateField.adjoin g.Eb (t : Set K)).algebraMap_mem (r : g.Eb)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  exact div_mem (hsub a ha) (hsub b hb)

theorem isFunctionField_of_isSeparatedVariety {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K]
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hch, -⟩, -⟩ := hX
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isFunctionField_of_isChart g (hch A hA)

theorem nonempty_level_of_isFunctionField {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (h : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) :
    Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) := by
  obtain ⟨s, hs⟩ := h
  exact Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (IntermediateField.fg_top_iff.mp ⟨s, hs⟩)

theorem levelFractionField {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameHasLevelForm g :=
  fun A => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_level_of_isFunctionField g (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isFunctionField_of_isSeparatedVariety g A.F.var)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
