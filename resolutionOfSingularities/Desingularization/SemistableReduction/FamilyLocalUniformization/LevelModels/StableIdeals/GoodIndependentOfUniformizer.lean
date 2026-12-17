import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem goodIndependentOfUniformizer {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodIndependentOfUniformizer g := by
  intro A R hR
  have hrad : ∀ x : A.K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x}) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {x} := by
    intro x
    simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, Submodule.span_eq]
  have hne : A.F.ϖ ≠ 0 := by
    intro h0
    have := A.F.nrm
    rw [h0, map_zero] at this
    simp at this
    exact (Real.exp_pos _).ne this
  have hlt : g.vE A.F.ϖ < 1 := by
    have h2 := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero, ← A.F.nrm] at h2
    exact_mod_cast h2
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates
  constructor
  · rintro ⟨C⟩
    exact ⟨{ C with bdry := ⟨g.π, g.π_ne, g.π_lt, hrad _⟩ }⟩
  · rintro ⟨C⟩
    exact ⟨{ C with bdry := ⟨A.F.ϖ, hne, hlt, by rw [A.F.const R hR]; exact hrad _⟩ }⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
