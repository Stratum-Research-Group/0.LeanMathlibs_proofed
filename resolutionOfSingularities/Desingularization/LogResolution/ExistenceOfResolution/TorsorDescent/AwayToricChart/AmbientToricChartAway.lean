import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ToricChartCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartMembership
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart.AmbientToricChartAway
open scoped BigOperators
section
universe u

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart.existsAmbientToricChartAwayAt_of_existsToricChartOfNormalizedBlowup (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsAmbientToricChartAwayAt k := by
  intro K K' _ _ _ _ _ _ _ _ p F₀ l X' hp hsnc R' hR' h1
  obtain ⟨I, hI, hIinv, hImono, hXY⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨hYv, hch⟩ := hA K K' p F₀ l X'.v X'.F.G I hp hsnc X'.indep X'.gen X'.deg0 X'.degv hI hIinv hImono
  have h1' : (1 : K') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullToExtension F₀.X F₀.π R' := by
    rw [← X'.piEq R' hR']
    exact h1
  obtain ⟨c, E, hE, hTch, hTinv, hR'T, hTY, hexact, hcentred⟩ := hch R' (hXY.1 hR') h1'
  obtain ⟨f, hfT, hfh, hfU, hsub, hinv⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.exists_homogeneous_away_subset_of_isOpenSubspace hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms k hB) X'.F.inv hR' hTch hTinv hR'T
  obtain ⟨hch', hspec⟩ := hB.away_chart hTch hfT hfU.2.1
  refine ⟨I, c, E, f, hXY, hYv, hE, hTch, hTinv, hR'T, hTY, hexact, hcentred, hfT, hfh, hfU, hch', hinv,
    by rw [hspec]; exact ⟨hR'T, hfU⟩, hsub, fun R'' hR'' => ?_⟩
  rw [hspec]
  have hx := hexact R'' (hXY.1 hR'')
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hx.1 h1).1, (hx.1 h1).2, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hx.2 ⟨h1, h2⟩, h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart.AmbientToricChartAway
