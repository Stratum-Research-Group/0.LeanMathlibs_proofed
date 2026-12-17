import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.CoverFromParts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.integralGradedChartsCover_of_parts {p : ℕ} [Fact p.Prime] (hPk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ExistsNormalBasicChart.{u} p) (hPre : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.PreimageGeneratorLocusEq.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicChartGraded.{u} p)
    (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroIntegralFraction.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicChartLocallyGraded.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralGradedCharts.IntegralGradedChartsCover.{u} p := by
  intro Tr κ δ E X hX qb hqb z
  obtain ⟨U, P, hP, h, d, f, hQ, hA, s, hz, hdom, hic⟩ := hPk Tr κ δ E X hX qb hqb z
  have hpre := hPre Tr κ δ E X hX qb hqb U P hP h d f hQ
  obtain ⟨hA', hi, hm, hw⟩ := hG Tr κ δ E X hX qb hqb U P hP h d f hQ hA hpre s
  obtain ⟨hinj, h0, hint, hfrac⟩ := hR Tr κ δ E X hX qb hqb U P hP h d f hQ hA hpre s
  have hloc := hL Tr κ δ E X hX qb hqb U P hP h d f hQ hA hpre s
  exact ⟨⟨X.D.Fb.basicOpen s, hA.basicOpen s⟩, hz, hA', hdom, hic,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (qb ⁻¹ᵁ X.D.Fb.basicOpen s), hi, hm, hw, hinj, h0, hint, hfrac, hloc⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.CoverFromParts
