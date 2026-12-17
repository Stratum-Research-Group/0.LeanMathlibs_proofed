import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.GoodUpOverPerfectField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelLocalizedChain
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem goodBelowOfUnitRadius_of_valuedGround {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodBelowOfUnitRadius g := by
  intro hpts A L B s hM S hS hv m hm q hq hu
  obtain ⟨R₀, hR₀, -, hd⟩ := (hpts A L B s hM).2.2.1 S hS hv
  obtain ⟨mA, hmA, hl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_of_forall₂_of_mem_right hM.lifts hm
  obtain ⟨p, hp, hN, hT, -⟩ := (hl S hS R₀ hR₀ hd).1 q hq
  have hTR : p.T ∈ R₀ := by
    obtain ⟨i, rfl, R', hR', hd'⟩ := hp
    exact hd'.1 (A.c.rad mA hmA i R' hR').1
  have hqT : q.T ∈ L.comapSubalgebra R₀ := by
    show L.incl q.T ∈ R₀
    rw [hT]
    exact hTR
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ p.T := by
    rw [← hT, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_iff]
    by_contra hn
    exact (hd.2 ⟨hqT, hn⟩).2 hu
  obtain ⟨C, -⟩ := A.c.unit mA hmA R₀ hR₀ p hp hU
  have hrad : ∀ x : A.K,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R₀ {x}) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ {x} := by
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
  exact ⟨R₀, ⟨hR₀, ⟨{ C with bdry := ⟨A.F.ϖ, hne, hlt, by
    rw [A.F.const R₀ hR₀]
    exact hrad _⟩ }⟩⟩, hd⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
