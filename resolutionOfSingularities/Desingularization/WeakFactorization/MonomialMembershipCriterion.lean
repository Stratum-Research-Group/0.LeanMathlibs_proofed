import Desingularization.WeakFactorization.ToricPointMonoids.LogCoordinates
import Desingularization.WeakFactorization.WallCharts.CharacterAlgebras.ChartGeneration
import Desingularization.WeakFactorization.MonomialMembershipCondition
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.WeakFactorization.WallCharts.CharacterAlgebras

universe u

private lemma coord_eq_zero_of_weight_zero {k K : Type u} [Field k] [Field K] [Algebra k K]
    (C : ToricChart k K) (hC : C.IsSmoothAt C.center) (j0 : Fin C.dim)
    (hj0 : ∀ p ∈ C.zeroWeightCone, p j0 = 0) (m : Fin C.dim → ℤ) (hm : C.weight m = 0) :
    m j0 = 0 := by
  obtain ⟨A0, d, W, hA0, -, hchar, hunr⟩ := hC
  obtain ⟨hfg, hfrac, -⟩ := hA0
  by_contra hne
  let lam : C.weightHom.ker →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ : Fin C.dim => ℤ) j0).comp C.weightHom.ker.subtype
  have hmk : m ∈ C.weightHom.ker := AddMonoidHom.mem_ker.mpr hm
  refine not_isAlgebraic_character hchar
    {q : C.weightHom.ker | (q : Fin C.dim → ℤ) ∈ C.exponentCone} lam ?_ ⟨m, hmk⟩ hne
    (isAlgebraic_of_unramified _ A0 hunr hfg hfrac _)
  intro q hq
  have hq0 : C.weightHom (q : Fin C.dim → ℤ) = 0 := AddMonoidHom.mem_ker.mp q.2
  have hz : (q : Fin C.dim → ℤ) ∈ C.zeroWeightCone := by
    unfold ToricChart.zeroWeightCone
    exact ⟨hq, hq0⟩
  exact hj0 _ hz

theorem toricPoint_monomial_mem_iff : ToricPointMonomialMemIff.{u} := by
  unfold ToricPointMonomialMemIff
  intro k K _ _ _ _ C R D T hC m hm
  refine ⟨fun hmem => ?_, fun hmem => monomial_mem_of_mem_toricPoint_monoid T hmem⟩
  obtain ⟨_, _, _, _, _, hclosed, _⟩ := ToricPointMonoids.exists_log_coordinates T hC
  have hcl : m ∈ AddSubgroup.closure C.zeroWeightCone :=
    mem_closure_of_weight_zero C
      (fun j0 _ hj0 m' hm' => coord_eq_zero_of_weight_zero C hC j0 hj0 m' hm') m hm
  exact hclosed m (AddSubgroup.closure_mono T.zeroWeightCone_subset hcl) hmem

end Desingularization.WeakFactorization
