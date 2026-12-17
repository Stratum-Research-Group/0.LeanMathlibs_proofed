import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFunctionField
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
universe u

theorem isMinimalGeneratingSystem_of_comp_equiv {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {ξ : Subalgebra g.vE.integer K} {n c : ℕ}
    (y : Fin c → K) (e : Fin n ≃ Fin c) (h : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ (y ∘ e)) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y := by
  refine ⟨?_, fun g hg hs l => ?_⟩
  · rw [h.1, EquivLike.range_comp]
  · have := h.2 (g ∘ e) (fun l => hg _) (by
      rw [show (∑ l, (g ∘ e) l * (y ∘ e) l) = ∑ l, g l * y l from Equiv.sum_comp e (fun l => g l * y l)]
      exact hs) (e.symm l)
    simpa using this

theorem mem_spec_self {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (ξ : Subalgebra g.vE.integer K)
    [IsLocalRing ξ] : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec ξ := by
  refine ⟨IsLocalRing.maximalIdeal ξ, (IsLocalRing.maximalIdeal.isMaximal ξ).isPrime, le_antisymm (fun x hx => mem_localizationAt_of_mem _ hx) ?_⟩
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hx
  · have hu : IsUnit b := by
      by_contra h
      exact hb ((IsLocalRing.mem_maximalIdeal b).2 h)
    exact ((_root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem ξ b).1 hu).2

end Desingularization.SemistableReduction.LevelIdeals
