import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.untiltPointCenter_of_bounds (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] (h1 : HasBoundaryCenterAndSupportMem Vp Λ kb) (h2 : BoundaryPointDominatedByChart Vp Λ kb) (h3 : MemZariskiChartSpecOfDominated Vp Λ kb) (h8 : ExistsLocalizingPolyPresentation Vp Λ kb) (h4 : ExistsUntiltExtensionOverFreeVariables Vp)
    (h6 : ExistsTeichmullerValuesWithUnitValue Vp) (h7 : ExtensionSupportMemChartSpec Vp Λ kb) (hExtCentredInChart : ExtensionIsCentredInChart Vp Λ kb) (hExtUniformNormLtOne : ExtensionUniformNormLtOne Vp Λ kb) : ExistsCentredLiftInCharts Vp Λ kb := by
  intro red mt t KV _ _ _ j F FV V TD ek m CD hstd hcov P hP
  obtain ⟨z, hzV, hzc, hzb, hPV⟩ := h1 red t F FV V ek hstd P hP
  obtain ⟨a, R, hR, hd1, hd2⟩ := h2 red t F FV V TD ek m CD hstd hcov z hzV hzb
  obtain ⟨hzA, hS⟩ := h3 red t F FV V TD ek (CD a) hstd z hzV R hR hd1 hd2
  have hPA := hS P.R hPV hzc.1
  obtain ⟨H, d₀, hHA, hHu, hd₀U, hHe⟩ := h8 red t F FV V TD ek (CD a) hstd z hzA R hR hd1 hd2
  have hle : ∀ x ∈ (CD a).zc.A, x ∈ z := by
    obtain ⟨q, -, rfl⟩ := hzA
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨c, hcU, hcv⟩ := h6 Λ KV t P z (FreeFiberCoordIndex (CD a)) H (unitCoords (CD a)) hzc (fun d => hle _ (hHA d)) hHu
  obtain ⟨Q', hr, ht, hsupp⟩ := h4 Λ KV TD.Kh t TD.ι (FreeFiberCoordIndex (CD a)) (freeFiberCoordValue (CD a)) P c (fun Pp h => (CD a).P.indep Pp h)
  have hv := hcv TD.Kh TD.ι (freeFiberCoordValue (CD a)) Q' hr ht
  obtain ⟨hQR, hh0⟩ := h7 red t F FV V TD ek (CD a) hstd P z hzA hzc hPA H d₀ hHA hd₀U hHe c hcU Q' hr ht hsupp hv
  obtain ⟨R', hR', hcen⟩ := hExtCentredInChart red t F FV V TD ek (CD a) hstd P z hzA hzc c hcU Q' hr ht hQR hh0
  have hQX : Q'.R ∈ TD.T.F.X := (TD.T.chR _ (CD a).mem).2.1 hQR
  obtain ⟨h1', hn⟩ := hExtUniformNormLtOne red t F FV V TD ek hstd P hP hPV Q' hr hQX
  exact ⟨a, Q', hr, ⟨hQX, h1', ⟨R', hR', hcen⟩, hn⟩, hn⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
