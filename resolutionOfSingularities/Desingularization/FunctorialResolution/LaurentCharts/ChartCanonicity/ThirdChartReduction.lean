import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartPairs
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.BaseChangeInvariance
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ThirdChartReduction
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ThirdChartPairsCanonical : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C →
      ∀ (C3 C3' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤))),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3 L → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3' L' → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCanonicalPair R W w C3 C3' L L'

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.canonical_chart_pairs_of_third_charts_canonical (h3 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ThirdChartPairsCanonical.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedChartsAreCanonical.{u} := by
  intro k _ _ p _ _ s j R W w G
  let _ := G.isDomain
  intro C hC
  refine ⟨?_, h3 k p s j R W w G C hC, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.chart_baseChange_invariance k p s j R W w G C hC⟩
  intro O₂ O₂' L L' h h'
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.canonicalPair_of_pinnedSecondChartLists p R W w G C hC O₂ O₂' L L' h h'

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ThirdChartReduction
