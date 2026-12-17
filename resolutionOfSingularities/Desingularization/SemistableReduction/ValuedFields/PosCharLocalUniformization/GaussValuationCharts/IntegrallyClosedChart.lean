import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.GaussValuationCharts.IntegrallyClosedMonomialSubalgebra
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleSemistableChart
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem isIntegrallyClosed_chart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hI : IsChartIndependent k Ω w) : SemistableChartLocalUniformization.IsNormalChart k Ω w := by
  intro K S
  have hind : AlgebraicIndependent k (Sum.elim S.x (Sum.elim S.y S.W)) := hI K S
  have hπ1 : (w.comap (algebraMap k Ω)) S.π ≤ 1 := S.pi_lt.le
  have hxp : ∏ i, S.x i ≠ 0 := by
    intro h0
    have h := S.prod_eq
    rw [h0, mul_zero] at h
    exact S.pi_ne ((map_eq_zero _).mp h.symm)
  have hx0 : S.x0 = algebraMap k Ω S.π / ∏ i, S.x i := by
    rw [eq_div_iff hxp]
    exact S.prod_eq
  have hB : SemistableChartLocalUniformization.baseAlgebra S = chartBaseMonomial (w.comap (algebraMap k Ω)) S.r (Fin S.c ⊕ Fin S.s) S.π S.x
      (Sum.elim S.y S.W) := by
    unfold SemistableChartLocalUniformization.baseAlgebra chartBaseMonomial
    congr 1
    rw [hx0, Set.Sum.elim_range, ← Set.union_assoc]
  intro a ha b hb hb0 hint
  rw [hB] at ha hb hint ⊢
  exact isIntegrallyClosed_monomialSubalgebra k Ω (w.comap (algebraMap k Ω)) S.r _ S.π S.x _ S.pi_ne hπ1 hind a ha b hb hb0 hint

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation
