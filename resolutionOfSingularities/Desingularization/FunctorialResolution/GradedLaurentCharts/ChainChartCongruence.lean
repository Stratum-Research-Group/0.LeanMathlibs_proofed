import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chainChart_congr_of_eq_before (A : Type u) [CommRing A] (gens gens' : ℕ → ℕ → List (FractionRing A))
    (par par' : ℕ → ℕ → ℕ × ℕ) : ∀ t : ℕ,
    (∀ t' < t, gens' t' = gens t' ∧ par' t' = par t') → ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens' par' t i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t i
  | 0, _, _ => rfl
  | t + 1, h, i => by
    have hstep := h t (Nat.lt_succ_self t)
    have hprev := chainChart_congr_of_eq_before A gens gens' par par' t
      (fun t' ht' => h t' (Nat.lt_succ_of_lt ht'))
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain, hstep.1, hstep.2, hprev]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chainChart_congr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence.{u} := by
  intro A _ gens gens' par par' t h i
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chainChart_congr_of_eq_before A gens gens' par par' t h i

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence
