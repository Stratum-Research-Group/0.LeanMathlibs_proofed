import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveTubePredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TubePointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.openMoveCharacterization_of_openTorusMove {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hLiesOverIffCompatReduction : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LiesOverIffHasCompatibleReduction Vp Λ kb) (hEx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsPointOverOnChart Vp Λ kb) (hUp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsCentredLiftInCharts Vp Λ kb)
    (hPT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsOpenMovePointOnLinkedChart Vp Λ kb)
    (h1 : OpenMoves.ExistsPolynomialExtensionOfTubeChart Vp Λ kb) (h3 : OpenMoves.ExistsPointOfBasicOpen Vp) (h4 : OpenMoves.NearOfReductionInSmallBall Vp Λ kb)
    (h5 : OpenMoves.ExistsCentredLiftOfNearPoint Vp Λ kb) (h6 : OpenMoves.ExistsTubePointWithAdjustedCoordinates Vp Λ kb) (h7 : OpenMoves.ExistsOpenTorusMoveOverOpenMove Vp Λ kb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.OpenMoveCharacterizationOnLinkedChartProductData Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V Tv r₀ KY _ _ Y hp tor hS hN hF₀ hB hCy hStd hr₀ hTv htor
    P P' hmove
  obtain ⟨hHB, -, -, hFX, hFG, hFπ, -, -, -, hAC, hSemi⟩ := id hS
  obtain ⟨a, Ph, hPr, hPh⟩ :=
    hUp red t X'.F FV V TD ek Y.m (fun a => (Y.L a).doubleChart) hS Y.good.2.2.2.1 P.1 P.2
  obtain ⟨E, hib, hA, -, -⟩ := h1 red t FV TD ek F₀ N X' V Tv r₀ KY Y hp hS hN hF₀ hB hCy hStd hr₀ hTv a
  obtain ⟨ζ, hζ, hlie, -⟩ := hEx red t X'.F FV V TD ek (Y.L a).doubleChart KY E hS P.1 Ph P.2 hPr hPh
  obtain ⟨j', τ₀, ξ, ξe, ρ, hL, hoff, hξe, hAdm, -, hRed, -⟩ :=
    (hLiesOverIffCompatReduction red t X'.F FV V TD ek (Y.L a).doubleChart KY E hp hS ζ P.1 hζ P.2).1 hlie
  obtain ⟨β, hβ, Φ⟩ := h7 red t FV TD ek F₀ N X' V Tv r₀ KY Y hp hS hN hF₀ hB hCy hStd hr₀ hTv tor htor a P P'
    j' τ₀ ξ ξe ρ hmove hL hoff hξe hAdm hRed
  obtain ⟨ρB, hρB⟩ := h3 (Y.L a).CoordAlgebra _ (Y.τ a) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial (Y.L a).doubleChart.zc.C ξ) ρ β hβ
  obtain ⟨Q, -, jQ, τQ, hLQ, hAdmQ, hRedQ⟩ :=
    hPT red t FV TD ek F₀ N X' V Tv r₀ (Y.L a) (Y.τ a) hp hFX hFG hFπ hN hF₀ hB hHB hAC hSemi hCy hStd hr₀ hTv
      (Y.isTau a) P j' τ₀ ξ ξe ρ β ρB hL hAdm hξe hRed hβ hρB
  have hSC := h4 red t FV TD ek F₀ N X' V Tv r₀ KY Y hp hS hN hF₀ hB hCy hStd hr₀ hTv a P Q j' jQ τ₀ τQ ξ ξe ρ β ρB
    hL hoff hξe hAdm hRed hβ hρB hLQ hAdmQ hRedQ
  obtain ⟨Qh, hQr, hQh⟩ := h5 red t FV TD ek F₀ N X' V Tv r₀ KY Y hp hS hN hF₀ hB hCy hStd hr₀ hTv a P Q Ph j' jQ τ₀ τQ
    hPr hPh hL hLQ hSC
  obtain ⟨ζ₀, hζ₀, hlie₀, -⟩ := hEx red t X'.F FV V TD ek (Y.L a).doubleChart KY E hS Q.1 Qh Q.2 hQr hQh
  obtain ⟨jQ', τQ', ξ', ξe', ρ', hLQ', hoff', hξe', hAdm', hX', -, -⟩ :=
    (hLiesOverIffCompatReduction red t X'.F FV V TD ek (Y.L a).doubleChart KY E hp hS ζ₀ Q.1 hζ₀ Q.2).1 hlie₀
  obtain ⟨ζ₀', rfl⟩ := TubePointExistence.exists_tubePoint_of_tiltFieldEmbedding_eq Y a E ζ₀ hA hib hζ₀
  have hint : ∀ x : Y.A a, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ₀'.1 x c := by
    intro x
    have hx : (x : KY) ∈ E.A := by rw [hA]; exact x.2
    obtain ⟨c, hc⟩ := hζ₀.2.1 ⟨x, hx⟩
    exact ⟨c, hc⟩
  rw [hib] at hX' hlie₀
  obtain ⟨ζQ, hintQ, hXQ, hlieQ⟩ := h6 red t FV TD ek F₀ N X' V Tv r₀ KY Y hp hS hN hF₀ hB hCy hStd hr₀ hTv a Q jQ jQ'
    τQ τQ' ξ ξ' ξe ξe' ζ₀' hLQ hAdmQ hoff hξe hLQ' hAdm' hoff' hξe' hint hX' hlie₀
  obtain ⟨ζ', hlie', hopen⟩ := Φ ρB hρB Q jQ τQ hLQ hAdmQ hRedQ ζQ hintQ hXQ hlieQ
  exact ⟨a, j', τ₀, ξ, ξe, ρ, β, ρB, Q, hL, hoff, hξe, hAdm, hRed, hβ, hρB, ⟨jQ, τQ, hLQ, hAdmQ, hRedQ⟩, ζQ, ζ',
    hintQ, hXQ, hlieQ, hlie', Relation.ReflTransGen.single ⟨a, hopen⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
