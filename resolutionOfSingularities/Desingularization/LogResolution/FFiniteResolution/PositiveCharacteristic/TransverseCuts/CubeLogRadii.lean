import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RelativeResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CubeFilling
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalPrincipalizationOrCube
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable logBound)
universe u

namespace ChartsOfCubeWithIrrationalRatio
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def lastIndexVars (s N : ℕ) : Finset Variable := (Finset.univ : Finset (Fin s)).image fun a => Sum.inr (a.val, N - 1)

theorem mem_lastIndexVars_iff {s N : ℕ} {u : Variable} : u ∈ lastIndexVars s N ↔ ∃ a : Fin s, u = Sum.inr (a.val, N - 1) := by
  simp only [lastIndexVars, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

noncomputable def logRadii (s : ℕ) (c : Fin s → ℝ) : Variable → ℝ :=
  Sum.elim (fun _ => 0) fun p => if h : p.1 < s then Real.log (c ⟨p.1, h⟩) else 0

theorem logRadii_apply {s N : ℕ} (c : Fin s → ℝ) (a : Fin s) : logRadii s c (Sum.inr (a.val, N - 1)) = Real.log (c a) := by
  simp [logRadii, a.2]

theorem mem_lastIndexVars_diff_empty {s N : ℕ} (a : Fin s) : (Sum.inr (a.val, N - 1) : Variable) ∈ (∅ ∪ lastIndexVars s N) \ ∅ := by
  rw [Finset.sdiff_empty, Finset.empty_union]
  exact mem_lastIndexVars_iff.2 ⟨a, rfl⟩

noncomputable def equivLastIndexVars (s N : ℕ) : Fin s ≃ ↥((∅ ∪ lastIndexVars s N) \ ∅) :=
  Equiv.ofBijective (fun a => ⟨_, mem_lastIndexVars_diff_empty (N := N) a⟩) ⟨fun a b h => by
      have := congrArg (fun x : ↥((∅ ∪ lastIndexVars s N) \ ∅) => x.1) h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact Fin.ext this.1,
    fun x => by
      obtain ⟨x, hx⟩ := x
      rw [Finset.sdiff_empty, Finset.empty_union] at hx
      obtain ⟨a, rfl⟩ := mem_lastIndexVars_iff.1 hx
      exact ⟨a, rfl⟩⟩

theorem variableExponent_eq_const {s N : ℕ} (hN : 0 < N) : (fun a : ↥((∅ ∪ lastIndexVars s N) \ ∅) => variableExponent a.1) = fun _ => N := by
  funext x
  obtain ⟨x, hx⟩ := x
  rw [Finset.sdiff_empty, Finset.empty_union] at hx
  obtain ⟨a, rfl⟩ := mem_lastIndexVars_iff.1 hx
  show N - 1 + 1 = N
  omega

theorem logBound_of_mem_lastIndexVars {s N : ℕ} (hN : 0 < N) {u : Variable} (hu : u ∈ lastIndexVars s N) : logBound u = N := by
  obtain ⟨a, rfl⟩ := mem_lastIndexVars_iff.1 hu
  show ((N - 1 : ℕ) : ℝ) + 1 = N
  rw [Nat.cast_sub hN, Nat.cast_one]; ring

theorem eq_of_log_eq_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hy1 : y < 1) (h : Real.log x = Real.log y) : x = y := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero] at h
    exact absurd h.symm (Real.log_neg hy hy1).ne
  · exact Real.log_injOn_pos (Set.mem_Ioi.2 h0) (Set.mem_Ioi.2 hy) h

theorem resolvedForSmaller_frame (Fm : FamilyProperties k) (Y : CubeSystem k) {m : ℕ} (h : (Y.A ∅).ResolvedForSmaller m 0) (S : Finset Variable) :
    (Y.A S).ResolvedForSmaller m S.card := by
  intro B hB
  apply h B
  rw [effectiveDim_frame_eq Fm Y S, rank_frame_eq_add_card Fm Y S] at hB
  rcases hB with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega, h3⟩

end ChartsOfCubeWithIrrationalRatio
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
