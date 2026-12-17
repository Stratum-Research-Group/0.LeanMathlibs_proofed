import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.LocalRefinement
import Desingularization.SemistableReduction.Patching.CubeFilling
import Desingularization.SemistableReduction.SncBlowups.CubeLocalUniformization
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.Cubes.LogNorm Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable logRadiusBound)
universe u

namespace ExistsModelNearClassOfCube
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def cubeVariables (s N : ℕ) : Finset Desingularization.Patching.Variable := (Finset.univ : Finset (Fin s)).image fun a => Sum.inr (a.val, N - 1)

theorem mem_cubeVariables_iff {s N : ℕ} {u : Desingularization.Patching.Variable} : u ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N ↔ ∃ a : Fin s, u = Sum.inr (a.val, N - 1) := by
  simp only [_root_.Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

noncomputable def logRadii (s : ℕ) (c : Fin s → ℝ) : Desingularization.Patching.Variable → ℝ :=
  Sum.elim (fun _ => 0) fun p => if h : p.1 < s then Real.log (c ⟨p.1, h⟩) else 0

theorem logRadii_inr_eq_log {s N : ℕ} (c : Fin s → ℝ) (a : Fin s) : logRadii s c (Sum.inr (a.val, N - 1)) = Real.log (c a) := by
  simp [logRadii, a.2]

theorem inr_mem_union_cubeVariables_sdiff {s N : ℕ} (a : Fin s) : (Sum.inr (a.val, N - 1) : Desingularization.Patching.Variable) ∈ (∅ ∪ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N) \ ∅ := by
  rw [Finset.sdiff_empty, Finset.empty_union]
  exact mem_cubeVariables_iff.2 ⟨a, rfl⟩

noncomputable def variableEquiv (s N : ℕ) : Fin s ≃ ↥((∅ ∪ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N) \ ∅) :=
  Equiv.ofBijective (fun a => ⟨_, inr_mem_union_cubeVariables_sdiff (N := N) a⟩) ⟨fun a b h => by
      have := congrArg (fun x : ↥((∅ ∪ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N) \ ∅) => x.1) h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact Fin.ext this.1,
    fun x => by
      obtain ⟨x, hx⟩ := x
      rw [Finset.sdiff_empty, Finset.empty_union] at hx
      obtain ⟨a, rfl⟩ := mem_cubeVariables_iff.1 hx
      exact ⟨a, rfl⟩⟩

theorem varExponent_cubeVariables_eq {s N : ℕ} (hN : 0 < N) : (fun a : ↥((∅ ∪ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N) \ ∅) => varExponent a.1) = fun _ => N := by
  funext x
  obtain ⟨x, hx⟩ := x
  rw [Finset.sdiff_empty, Finset.empty_union] at hx
  obtain ⟨a, rfl⟩ := mem_cubeVariables_iff.1 hx
  show N - 1 + 1 = N
  omega

theorem logRadiusBound_eq_of_mem_cubeVariables {s N : ℕ} (hN : 0 < N) {u : Desingularization.Patching.Variable} (hu : u ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.ExistsModelNearClassOfCube.cubeVariables s N) : Desingularization.Patching.logRadiusBound u = N := by
  obtain ⟨a, rfl⟩ := mem_cubeVariables_iff.1 hu
  show ((N - 1 : ℕ) : ℝ) + 1 = N
  rw [Nat.cast_sub hN, Nat.cast_one]; ring

theorem eq_of_log_eq_log_of_lt_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hy1 : y < 1) (h : Real.log x = Real.log y) : x = y := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero] at h
    exact absurd h.symm (Real.log_neg hy hy1).ne
  · exact Real.log_injOn_pos (Set.mem_Ioi.2 h0) (Set.mem_Ioi.2 hy) h

theorem existsIdealSeeingOfSmaller_frame_of_empty (Fm : CubeTorusBallProperties k) (Y : CubeSystem k) {m : ℕ} (h : (Y.A ∅).ExistsIdealSeeingOfSmaller m 0) (S : Finset Desingularization.Patching.Variable) :
    (Y.A S).ExistsIdealSeeingOfSmaller m S.card := by
  intro B hB
  apply h B
  rw [dim_frame_eq_dim_frame_empty Fm Y S, rank_frame_eq_rank_frame_empty_add_card Fm Y S] at hB
  rcases hB with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega, h3⟩

end ExistsModelNearClassOfCube
end Desingularization.SemistableReduction.SingularLocusIdeals
