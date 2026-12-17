import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ChartPackageData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsChart_of_localCoordinatesGenerate (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (h1 : LocalCoordinatesGenerate Vp Λ kb) (h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.ChartCoordsArePBasis Vp Λ kb) (h3 : PBasisOfFormallyUnramified.{u}) (h4 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.ExistsChartPackageData Vp Λ kb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ProductChartDataExists Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L KY _ _ ib N1 β wβ G bx τ hN hek hp hG hΛ hind htop hH0 hgh hτ hT0
    hADD hX hk hdet hrow hbx
  obtain ⟨D⟩ := h4 red t FV TD ek F₀ N X' V L KY ib N1 β wβ G bx τ hN hek hp hG hΛ hind htop hH0 hgh hτ hT0 hADD hX hk hdet
    hrow hbx
  have hA := h2 red t FV TD ek F₀ N X' V L KY ib N1 β G D.H hind htop D.Hne hdet
  have hmem : ∀ a, (mixedCoordinates L ib β G fun i => (D.θB i : KY)).allCoords a ∈ D.A := fun a => by
    rw [← D.hzB a]
    exact (D.zB a).2
  have hfun : (fun a => (⟨(mixedCoordinates L ib β G fun i => (D.θB i : KY)).allCoords a, hmem a⟩ : D.A)) = D.zB :=
    funext fun a => Subtype.ext (D.hzB a).symm
  have hB := h3 kb KY D.A (mixedCoordinates L ib β G fun i => (D.θB i : KY)) (mixedCoordinates L ib β G fun i => ib (L.doubleChart.radiusCoord i)) hmem rfl rfl
    hA.1 D.fg D.frac (by rw [hfun]; exact D.unr)
  have hMixedCoordsIsPBasis : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart D.A (mixedCoordinates L ib β G fun i => ib (L.doubleChart.radiusCoord i)) := by
    rw [D.A_eq]
    exact hA.2
  exact ⟨{ D with sepA := hA.1, sepB := hB.1, etA := hMixedCoordsIsPBasis, etB := hB.2, lc1 := h1 red t FV TD ek F₀ N X' V L KY ib N1 β G D.H D.A D.hRb D.«πA» D.s hind D.Hne hdet D.A_eq D.hπA D.hs }⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
