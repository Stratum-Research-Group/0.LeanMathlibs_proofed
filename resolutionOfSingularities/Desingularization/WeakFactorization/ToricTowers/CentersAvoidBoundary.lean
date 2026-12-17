import Desingularization.WeakFactorization.TorusChart.CenterTransversality.TowerPoints
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality

universe u

private theorem dominates_trans_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {A B C : Subalgebra k K}
    (h1 : LogRegularModels.Dominates A B) (h2 : LogRegularModels.Dominates B C) : LogRegularModels.Dominates A C := by
  unfold LogRegularModels.Dominates at *
  exact ⟨le_trans h2.1 h1.1, h2.2.trans h1.2⟩

private theorem one_mem_pullback_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {X : LogRegularModels.Model k K}
    {I : LogRegularModels.IdealSheaf k K} {R x : Subalgebra k K} (hx : x ∈ X) (hd : LogRegularModels.Dominates R x)
    (h1 : (1 : K) ∈ I x) : (1 : K) ∈ LogRegularModels.pullback X I R := by
  unfold LogRegularModels.pullback LogRegularModels.spanIn
  exact Submodule.subset_span ⟨x, hx, hd, h1⟩

theorem centers_avoid_boundary (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.CentersOff k := by
  unfold Desingularization.WeakFactorization.ToricTowers.CentersOff
  intro K L _ _ _ _ S T DZ hA hDZ hV _ hLast hUnit q R hR h1
  by_contra hC
  unfold WallSideData.Admissible at hA
  obtain ⟨-, -, -, -, -, hCR, -⟩ := hA
  unfold IsChamberResolution at hCR
  have hW := S.wallSpace.isVariety_space
  have h0 : ∀ R ∈ T.spaces 0, T.divisors 0 R ⊆ R := by
    intro R0 hR0
    rw [T.space_zero] at hR0
    rw [T.divisor_zero]
    exact ideal_subset_of_isIdeal hCR.1 hCR.2.1 hR0
  have hRloc : IsLocalRing R := tower_point_isLocalRing T hV hR
  obtain ⟨x, hx, hRx, h1x⟩ := exists_point_of_one_mem_pullback hW hDZ hRloc h1
  obtain ⟨R2, hR2, hR2R⟩ := exists_last_point_dominating T hV (T.length - q.val) q.val (by omega) R hR
  have hsub := later_points_nonunit_of_center T hV h0 q.val q.isLt hR hC T.length q.isLt le_rfl R2 hR2 hR2R
  have hR2loc : IsLocalRing R2 := tower_point_isLocalRing T hV hR2
  obtain ⟨⟨Rt, hRt, hR2Rt⟩, hrad⟩ := hLast R2 hR2
  have hRt' := hRt
  unfold WallSideData.weightedSpace weightedModel LogRegularModels.normalizedBlowup at hRt'
  obtain ⟨y, hy, -, -, -, -, -, -, hRty⟩ := hRt'
  have hxy : x = y := eq_of_dominated_by_common hW hx hy hR2loc (dominates_trans_aux hR2R hRx)
    (dominates_trans_aux hR2Rt hRty)
  subst hxy
  have h1t := one_mem_pullback_aux (I := DZ) hx hRty h1x
  have h1d := hUnit Rt hRt h1t
  have h1p := one_mem_pullback_aux (I := S.divisorAbove) hRt hR2Rt h1d
  have h1r : (1 : K) ∈ LogRegularModels.radical R2 (LogRegularModels.pullback S.weightedSpace S.divisorAbove R2) := by
    unfold LogRegularModels.radical LogRegularModels.spanIn
    refine ⟨R2.one_mem, 1, ?_⟩
    rw [pow_one]
    exact Submodule.subset_span h1p
  rw [← hrad] at h1r
  unfold LogRegularModels.radical at h1r
  obtain ⟨-, n, hn⟩ := h1r
  rw [one_pow] at hn
  exact one_notMem_nonunits R2 (span_subset_nonunits_of_local hR2loc hsub hn)

end Desingularization.WeakFactorization.ToricTowers
