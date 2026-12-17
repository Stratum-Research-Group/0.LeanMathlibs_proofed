import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    (U : X.V.Opens) (z : X.V) (hzU : z ∈ U) (hz : z ∈ (X.π.support : Set X.V)) :
    ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ),
      χ.IsStrictWithColours X L γ ∧ IsOpenImmersion χ.c ∧ z ∈ Set.range χ.c.base ∧ Set.range χ.c.base ⊆ (U : Set X.V) := by
  obtain ⟨χ, L, hoi, hz', hU, hd1, hd2, hft, hpi, hcol, hT⟩ := h X.V X.str X.π X.B X.crs U z hzU hz
  obtain ⟨γ, hαγ, hTm⟩ := hT X.Tm X.r0 X.Tm_inv X.Tm_pow
  refine ⟨χ, L, γ, ⟨hd1, hd2, hft, hαγ, hpi, hTm, ?_, hcol⟩, hoi, hz', hU⟩
  intro l hl
  have h1 := χ.C.α_pos l hl
  rw [hαγ l] at h1
  rcases Nat.eq_zero_or_pos (γ l) with h0 | h0
  · rw [h0, mul_zero] at h1; omega
  · exact h0

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_strict_chart_of_strict_charts (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.StrictChartsCoverBoundary.{u} p := by
  intro V s π ι B hcrs z hz
  obtain ⟨χ, L, -, hz', -, -, -, -, hpi, hcol, -⟩ := h V s π B hcrs ⊤ z trivial hz
  exact ⟨χ, ⟨hpi, fun n => ⟨L n, (hcol n).1, (hcol n).2⟩⟩, hz'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
