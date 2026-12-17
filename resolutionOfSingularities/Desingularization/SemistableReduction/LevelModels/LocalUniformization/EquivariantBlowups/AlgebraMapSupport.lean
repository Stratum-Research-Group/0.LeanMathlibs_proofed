import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary

namespace Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} {K : Type u} [Field K] [Algebra k K]

theorem SeminormPoint.algebraMap_mem_support (w : SeminormPoint vk K) (c : k) : algebraMap k K c ∈ w.R := by
  by_cases h0 : c = 0
  · rw [h0, map_zero]
    exact w.R.zero_mem
  by_contra hn
  have h1 := w.junk _ hn
  rcases w.triv with h | h
  · rw [h c] at h1
    have h2 : vk c = 0 := by exact_mod_cast h1
    exact h0 ((Valuation.zero_iff vk).1 h2)
  · rw [h c h0] at h1
    exact one_ne_zero h1

end Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
