import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.InvariantChartsCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.PulledFractions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.QuotientCharts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.grading_isValid {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) : X.D.gY.IsGradedCover := by
  obtain ⟨-, -, ⟨⟨-, -, -, -, -, -, -, -, hgY, -⟩, -⟩, -⟩ := h
  exact hgY

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.quotientCharts_of_invariantGradedChartsCover {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.InvariantGradedChartsCover.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.GradedQuotientChartsExist.{u} p := by
  intro Tr κ δ E X hIn qb hqb z
  obtain ⟨V, hz, hP, 𝒜, hi, hm, hw, hinj, hrange, hL⟩ := hC Tr κ δ E X hIn qb hqb z
  exact ⟨V, hz, hP, 𝒜, hi, hm, hw, hinj, hrange, fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.pulledFractions_eq_localFractions X.σ X.D.gY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.grading_isValid hIn) hP 𝒜 hi hm hx (hL x hx)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.quotientCharts_of_integralGradedChartsCover {p : ℕ} [Fact p.Prime] (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IntegralGradedChartsCover.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.GradedQuotientChartsExist.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.quotientCharts_of_invariantGradedChartsCover (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.invariantGradedChartsCover_of_integralGradedChartsCover hI)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.QuotientCharts
