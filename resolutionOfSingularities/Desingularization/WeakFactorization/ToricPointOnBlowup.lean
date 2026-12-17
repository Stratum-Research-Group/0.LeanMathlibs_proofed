import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.ToricPoint
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.ToricPointConstruction

universe u

theorem exists_toricPoint_on_blowup : ExistsToricPointOnBlowup.{u} := by
  unfold ExistsToricPointOnBlowup
  intro k K _ _ _ _ C Inv S R1 R hinv _ hsm hall hsum hR1 hR g κ lj hg hκ
  let D : ChartPointData k K :=
    { chart := C, invertedIndices := Inv, levels := S, generator := g, shift := κ, level := lj, point := R }
  have H : D.Hypotheses :=
    ChartPointData.hypotheses_of (D := D) (R1 := R1) hinv (fun j hj => hκ j hj.1 hj.2) hg hR1 hR
  refine ⟨D.toricPoint H hsm hR1 hR hsum hall, fun j => ?_, fun j _ => rfl⟩
  show j ∈ D.freeIndices ↔ _
  rw [ChartPointData.mem_freeIndices]
  exact and_assoc

end Desingularization.WeakFactorization
