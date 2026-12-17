import Desingularization.WeakFactorization.WallAndWeightConditions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u

theorem weight_product_off_locus : WeightProductOffLocus.{u} := by
  intro k K L _ _ _ _ _ _ F Y I Wd N' R hR h1
  obtain ⟨base, boundary, space, charts, minus, plus⟩ := Wd
  
  have hw : ∀ l ∈ weightRange N', 1 ∈ weightIdeal F charts l R := by
    intro l hl
    solve_by_elim
  
  unfold idealProduct LogRegularModels.spanIn
  exact Submodule.subset_span ⟨fun _ => 1, hw, Finset.prod_const_one.symm⟩

end Desingularization.WeakFactorization
