import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialPointIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

variable (k : Type u) [CommRing k]

theorem existsLocalizedToricChartOfBlowup_of_toricChart [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k) : ExistsLocalizedToricChartOfBlowupOverBase k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red e m s t φ hW F₀ l X' hsnc R' hR' h1
  obtain ⟨I, hI, hIinv, hImono, hXY⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨hYv, hch⟩ := hA K K' p κ red e m s t φ hW F₀ l X'.v X'.F.G I hsnc X'.indep X'.gen X'.deg0 X'.degv hI hIinv hImono
  have h1' : (1 : K') ∉ pullToExtension F₀.X F₀.π R' := by
    rw [← X'.piEq R' hR']
    exact h1
  obtain ⟨c, E, hE, hTch, hTinv, hR'T, hTY, hexact, hcentred⟩ := hch R' (hXY.1 hR') h1'
  obtain ⟨f, hfT, hfh, hfU, hsub, hinv⟩ := VarietyProperties.exists_homogeneous_away_subset_of_isOpenSubspace hB (gradingProperties_of_chartAxioms k hB) X'.F.inv hR' hTch hTinv hR'T
  obtain ⟨hch', hspec⟩ := hB.away_chart hTch hfT hfU.2.1
  refine ⟨I, c, E, f, hXY, hYv, hE, hTch, hTinv, hR'T, hTY, hexact, hcentred, hfT, hfh, hfU, hch', hinv,
    by rw [hspec]; exact ⟨hR'T, hfU⟩, hsub, fun R'' hR'' => ?_⟩
  rw [hspec]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨((hexact R'' (hXY.1 hR'')).1 h1).1, ((hexact R'' (hXY.1 hR'')).1 h1).2, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(hexact R'' (hXY.1 hR'')).2 ⟨h1, h2⟩, h3⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
