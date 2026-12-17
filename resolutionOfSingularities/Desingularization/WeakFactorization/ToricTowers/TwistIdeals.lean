import Desingularization.WeakFactorization.ToricTowers.GradedIdealCharts
import Desingularization.WeakFactorization.ToricTowers.LocallyPrincipalWeightedIdeal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan ChartColon SpanSpreading

universe u

theorem twist_ideal_congr {k K : Type u} [Field k] [Field K] [Algebra k K] {A A' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {N : ℕ} {sg v : ℤ}
    {R : Subalgebra k K} (h : A R = A' R) : weightedSections A N sg v R = weightedSections A' N sg v R := by
  simp only [weightedSections, h]

theorem twist_ideal_is_local_of (k : Type u) [Field k] [PerfectField k] (hAC : GradedPiecesCoherent k) (hA : WeightIdealLocal' k)
    (hC : GoodChartOfIsChartAt k) (hO : WeightedMonomial k) : WeightedIdealLocallyPrincipal k := by
  classical
  have hBs := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  intro K L _ _ _ _ S T r hH R0 hR0 v
  have hS : S.Admissible := hH.1
  have hsg : S.sign = 1 ∨ S.sign = -1 := hS.1
  have hN : 0 < S.bound := S.wallSpace.weightBound_pos
  obtain ⟨hLies, hTor, -⟩ : S.LiesOver T.last ∧ S.ToricEverywhere T.last T.lastDivisor ∧ S.AllLevelsGood T.last T.lastDivisor r :=
    ⟨hH.7, hH.8, hH.9⟩
  
  have hpt : ∀ R ∈ T.last, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R →
      ∃ β : K, β ≠ 0 ∧ weightedSections (S.weightIdeal (S.sign * S.bound)) S.bound S.sign v R =
        _root_.Desingularization.LogRegularModels.spanIn R {β} := by
    intro R hR hRl
    obtain ⟨x, hx, hRx⟩ := hLies R hR
    obtain ⟨W⟩ := hTor x hx R hR hRx
    have hgood : GoodChart (S.chamberIndex x) := hC K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx ((hS.2.2.2.1 x hx).1)
    obtain ⟨c, -, -, hc⟩ := hO K (S.chamberIndex x) S.bound S.sign R T.lastDivisor W hgood hN hsg v
    refine ⟨(S.chamberIndex x).monomial c, MonomialSpan.monomial_ne_zero _ _, ?_⟩
    rw [← hc]
    exact twist_ideal_congr (hA K L S hS x hx R hRl hRx _)
  obtain ⟨B, hBc, hR0B, hBsub, -, a0, ha0, hprin⟩ := exists_chart_at_tower_last k hAC hA hH ∅ hR0
  have hloc : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec B, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R :=
    fun R hR => (hBs.spec_iff.mp hR).1
  set c : K := a0 ^ (-(S.sign * v)) with hcdef
  have hc0 : c ≠ 0 := zpow_ne_zero _ ha0
  have hWS : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec B,
      weightedSections (S.weightIdeal (S.sign * S.bound)) S.bound S.sign v R = {g | g ^ S.bound * c ∈ R} :=
    fun R hR => ChartColon.twist_ideal_eq_of_principal ha0 (hprin R hR)
  obtain ⟨Tg, hTfin, -, hTg⟩ := ChartColon.exists_finite_twist_generators hBs hBc hc0 hN
  
  have hspanT : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec B,
      weightedSections (S.weightIdeal (S.sign * S.bound)) S.bound S.sign v R =
        _root_.Desingularization.LogRegularModels.spanIn R Tg := by
    intro R hR
    obtain ⟨β, -, hβ⟩ := hpt R (hBsub hR) (hloc R hR)
    apply Set.Subset.antisymm
    · intro g hg
      rw [hWS R hR] at hg
      exact (hTg R hR).2 g hg
    · rw [hβ]
      apply MonomialSpan.span_subset_of_subset_span
      intro t ht
      rw [← hβ, hWS R hR]
      exact (hTg R hR).1 t ht
  obtain ⟨β0, hβ0, hβ0R0⟩ := hpt R0 hR0 (hloc R0 hR0B)
  have heq : _root_.Desingularization.LogRegularModels.spanIn R0 Tg = _root_.Desingularization.LogRegularModels.spanIn R0 {β0} := by
    rw [← hspanT R0 hR0B, hβ0R0]
  obtain ⟨f, hfB, hfu, hspread⟩ := SpanSpreading.exists_unit_spreading_span_eq hBs hR0B hTfin (Set.finite_singleton β0) heq
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hAc, hspecA⟩ := hBs.away_chart hBc hfB hf0
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away B f, hAc, ?_, ?_, β0, hβ0, ?_⟩
  · rw [hspecA]; exact ⟨hR0B, hfu⟩
  · rw [hspecA]; exact fun R hR => hBsub hR.1
  · intro R hR
    rw [hspecA] at hR
    rw [hspanT R hR.1, hspread R hR.1 hR.2]

end Desingularization.WeakFactorization.ToricTowers
