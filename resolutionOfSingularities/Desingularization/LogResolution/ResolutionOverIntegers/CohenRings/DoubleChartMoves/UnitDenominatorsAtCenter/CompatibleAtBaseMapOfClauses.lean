import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SectionLiftConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]

theorem compatibleAtBaseMap_of_equations_of_pointClauses (hE : SectionLiftsCompatibleEquations.{u} Vp Λ kb) (hP : SectionLiftsCompatiblePointClauses.{u} Vp Λ kb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.CompatibleAtBaseMap.{u} Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    i i' R hi hi' hR hR' hπ u u' hu hu'
  obtain ⟨cS, cL⟩ := hE red t FV TD ek F₀ N X' V KY G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    i i' R hi hi' hR hR' hπ u u' hu hu'
  obtain ⟨z12, z21, zx, zπ⟩ := hP red t FV TD ek F₀ N X' V KY G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    i i' R hi hi' hR hR' hπ u u' hu hu'
  exact ⟨cS, cL, z12, z21, zx, zπ⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility
