import Desingularization.WeakFactorization.BoundaryReductions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Assembly
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

theorem chains_exist_of_chambers_walls (hAB : ∀ (k : Type u) [Field k], ChambersWithBoundaryExist.{u} k)
    (hCM : ChamberResolutionExists'.{u}) (hJ : ZigzagAcrossWallWithBoundary.{u}) : BoundaryChamberChainsExist.{u} := by
  intro k _ _ p _ _ K _ _ Y I D₂ hYn hYr hIc hDc hnc hpr hBr hBnc
  obtain ⟨L, _, _, F, m, c, w, hc0, hcl, -, hch0, hchl, -, hwb, hw⟩ :=
    hAB k p K Y I D₂ hYn hYr hIc hDc hnc hpr hBr hBnc
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hl : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hl] at hcl
    exact ⟨⟨0, fun _ => Y, hcl.symm.trans hc0, rfl, fun i => i.elim0⟩⟩
  · have hex : ∀ j : Fin (m + 1), ∃ X Dr, IsChamberResolution F (c j) X Dr := by
      intro j
      refine hCM F (c j) ?_
      by_cases hj : (j : ℕ) < m
      · exact ⟨Y, mulIdeal I D₂, w ⟨j, hj⟩, Or.inl ((hw _).1.trans (congrArg c (Fin.ext rfl)))⟩
      · have hjm : (j : ℕ) = m := by have := j.isLt; omega
        refine ⟨Y, mulIdeal I D₂, w ⟨m - 1, by omega⟩, Or.inr ((hw _).2.trans (congrArg c ?_))⟩
        ext
        simp only [Fin.val_succ]
        omega
    choose X Dr hX using hex
    refine ⟨⟨m, X, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, -, -, -, -, h6, -⟩ := hX 0
      rw [h6 hch0, hc0]
    · obtain ⟨-, -, -, -, -, h6, -⟩ := hX (Fin.last m)
      rw [h6 hchl, hcl]
    · intro i
      have hm' : IsChamberResolution F (w i).minus (X i.castSucc) (Dr i.castSucc) := by
        rw [(hw i).1]; exact hX _
      have hp' : IsChamberResolution F (w i).plus (X i.succ) (Dr i.succ) := by
        rw [(hw i).2]; exact hX _
      exact hJ F Y I D₂ (w i) (X i.castSucc) (X i.succ) (Dr _) (Dr _) hYn hYr hIc hDc hnc hpr
        (hwb i) hm' hp'

end Desingularization.WeakFactorization.Assembly
