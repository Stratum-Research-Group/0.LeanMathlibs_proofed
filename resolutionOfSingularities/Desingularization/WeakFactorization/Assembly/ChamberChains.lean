import Desingularization.WeakFactorization.Gluing.GluingConditions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Assembly
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.Gluing

universe u

private theorem chamberChains_space_eq_of_unit_boundary {k K L : Type u} [Field k] [PerfectField k]
    [Field K] [Algebra k K] [Field L] [Algebra k L] (hU : NormalizedBlowupOfUnit.{u})
    {F : GradedExtension k K L} {C : Chamber F} {X : LogRegularModels.Model k K}
    {Dr : LogRegularModels.IdealSheaf k K} (hB : ∀ R ∈ C.base, 1 ∈ C.boundary R)
    (hres : IsChamberResolution F C X Dr) : X = C.space := by
  unfold IsChamberResolution at hres
  obtain ⟨-, -, -, -, ⟨J, hJ, hX, hJ1⟩, -, -⟩ := hres
  rw [hX]
  refine hU C.space J C.isVariety_space hJ fun R0 hR0 => hJ1 R0 hR0 ?_
  intro A hA _ R hR _
  apply hB
  rw [C.cover.2.2.1]
  exact Set.mem_biUnion hA hR

theorem chamber_chains_exist_of (hAB : ∀ (k : Type u) [Field k], Desingularization.WeakFactorization.BirationalCobordism.ChamberFactorization.{u} k)
    (hCM : ChamberResolutionExists'.{u}) (hU : NormalizedBlowupOfUnit.{u}) (hJ : WallJoin.{u}) : ChamberChainsExist.{u} := by
  intro k _ _ p _ _ K _ _ Y I hY hreg hI hreg'
  obtain ⟨L, _, _, F, m, c, w, h0, hlast, -, hb0, hblast, hw⟩ := hAB k p K Y I hY hreg hI hreg'
  obtain _ | m := m
  · exact ⟨⟨0, fun _ => Y, hlast.symm.trans h0, rfl, fun i => i.elim0⟩⟩
  have hadj : ∀ j : Fin (m + 2), ∃ (Y' : LogRegularModels.Model k K)
      (I' : LogRegularModels.IdealSheaf k K) (Wd : Wall F Y' I'), Wd.minus = c j ∨ Wd.plus = c j := by
    intro j
    by_cases hj : (j : ℕ) < m + 1
    · exact ⟨Y, I, w ⟨j, hj⟩, Or.inl ((hw ⟨j, hj⟩).1.trans (congrArg c (Fin.ext rfl)))⟩
    · have hl : (Fin.last m).succ = j := Fin.ext (by
        have := j.isLt
        simp only [Fin.val_succ, Fin.val_last]
        omega)
      exact ⟨Y, I, w (Fin.last m), Or.inr ((hw _).2.trans (congrArg c hl))⟩
  choose X Dr hXD using fun j => hCM F (c j) (hadj j)
  refine ⟨⟨m + 1, X, ?_, ?_, fun j => hJ F Y I (w j) _ _ (Dr j.castSucc) (Dr j.succ) hY hreg hI ?_ ?_⟩⟩
  · rw [chamberChains_space_eq_of_unit_boundary hU hb0 (hXD 0), h0]
  · rw [chamberChains_space_eq_of_unit_boundary hU hblast (hXD _), hlast]
  · rw [(hw j).1]
    exact hXD _
  · rw [(hw j).2]
    exact hXD _

end Desingularization.WeakFactorization.Assembly
