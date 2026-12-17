import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubePullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {b}, b ∈ l' → ∃ a ∈ l, R a b := by
  intro l l' h
  induction h with
  | nil =>
    intro b hb
    cases hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem prod_zpow_piSingle {K' : Type u} [Field K'] {s : ℕ} (v : Fin s → K') (b : Fin s) (n : ℤ) :
    ∏ a, v a ^ ((Pi.single b n : Fin s → ℤ) a) = v b ^ n := by
  rw [Finset.prod_eq_single b]
  · rw [Pi.single_eq_same]
  · intro a _ hab
    rw [Pi.single_eq_of_ne hab, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem span_subset_of_subset {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {S : Set K}
    (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a y _ hy => ?_) hx
  exact R.mul_mem a.2 hy

theorem exists_pos_nat_exp_neg_lt {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, 0 < N ∧ Real.exp (-(N : ℝ)) < c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log c)
  refine ⟨n + 1, n.succ_pos, ?_⟩
  rw [← Real.exp_log hc]
  apply Real.exp_lt_exp.2
  push_cast
  linarith
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube
