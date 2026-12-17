import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LocalCubeRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.GermFilling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SeeingModelsOfCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex variableBound)
universe u

namespace ExistsSeeingModelOfCube
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def lastLayerVariables (s N : ℕ) : Finset VariableIndex := (Finset.univ : Finset (Fin s)).image fun a => Sum.inr (a.val, N - 1)

theorem mem_lastLayerVariables_iff {s N : ℕ} {u : VariableIndex} : u ∈ lastLayerVariables s N ↔ ∃ a : Fin s, u = Sum.inr (a.val, N - 1) := by
  simp only [lastLayerVariables, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

noncomputable def logRadii (s : ℕ) (c : Fin s → ℝ) : VariableIndex → ℝ :=
  Sum.elim (fun _ => 0) fun p => if h : p.1 < s then Real.log (c ⟨p.1, h⟩) else 0

theorem logRadii_inr {s N : ℕ} (c : Fin s → ℝ) (a : Fin s) : logRadii s c (Sum.inr (a.val, N - 1)) = Real.log (c a) := by
  simp [logRadii, a.2]

theorem inr_mem_empty_union_lastLayerVariables_sdiff {s N : ℕ} (a : Fin s) : (Sum.inr (a.val, N - 1) : VariableIndex) ∈ (∅ ∪ lastLayerVariables s N) \ ∅ := by
  rw [Finset.sdiff_empty, Finset.empty_union]
  exact mem_lastLayerVariables_iff.2 ⟨a, rfl⟩

noncomputable def cubeVariableEquiv (s N : ℕ) : Fin s ≃ ↥((∅ ∪ lastLayerVariables s N) \ ∅) :=
  Equiv.ofBijective (fun a => ⟨_, inr_mem_empty_union_lastLayerVariables_sdiff (N := N) a⟩) ⟨fun a b h => by
      have := congrArg (fun x : ↥((∅ ∪ lastLayerVariables s N) \ ∅) => x.1) h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact Fin.ext this.1,
    fun x => by
      obtain ⟨x, hx⟩ := x
      rw [Finset.sdiff_empty, Finset.empty_union] at hx
      obtain ⟨a, rfl⟩ := mem_lastLayerVariables_iff.1 hx
      exact ⟨a, rfl⟩⟩

theorem variableBoundExponent_eq_const {s N : ℕ} (hN : 0 < N) : (fun a : ↥((∅ ∪ lastLayerVariables s N) \ ∅) => variableBoundExponent a.1) = fun _ => N := by
  funext x
  obtain ⟨x, hx⟩ := x
  rw [Finset.sdiff_empty, Finset.empty_union] at hx
  obtain ⟨a, rfl⟩ := mem_lastLayerVariables_iff.1 hx
  show N - 1 + 1 = N
  omega

theorem variableBound_of_mem_lastLayerVariables {s N : ℕ} (hN : 0 < N) {u : VariableIndex} (hu : u ∈ lastLayerVariables s N) : variableBound u = N := by
  obtain ⟨a, rfl⟩ := mem_lastLayerVariables_iff.1 hu
  show ((N - 1 : ℕ) : ℝ) + 1 = N
  rw [Nat.cast_sub hN, Nat.cast_one]; ring

theorem eq_of_log_eq_of_lt_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hy1 : y < 1) (h : Real.log x = Real.log y) : x = y := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero] at h
    exact absurd h.symm (Real.log_neg hy hy1).ne
  · exact Real.log_injOn_pos (Set.mem_Ioi.2 h0) (Set.mem_Ioi.2 hy) h

theorem frame_extendsEquivalenceOnSmallerFrames (Fm : CubeFamilyProperties vk) (Y : CubeSystem vk) {m : ℕ} (h : (Y.A ∅).ExtendsEquivalenceOnSmallerFrames m 0) (S : Finset VariableIndex) :
    (Y.A S).ExtendsEquivalenceOnSmallerFrames m S.card := by
  intro B hB
  apply h B
  rw [frame_dim_eq Fm Y S, frame_rank_eq_add_card Fm Y S] at hB
  rcases hB with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega, h3⟩

end ExistsSeeingModelOfCube
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
