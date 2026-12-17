import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ChartTransferPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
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
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

namespace PointOnChartComposition

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PointOnChartComposition.comp_symm_comp {A B W : Type u} [CommRing A] [CommRing B] [CommRing W] (e : A ≃+* B) (j : A →+* W) :
    (j.comp e.symm.toRingHom).comp e.toRingHom = j :=
  RingHom.ext fun s => by simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PointOnChartComposition.fun_cast_symm_cast {α : Type u} {a b : ℕ} (h : a = b) (τ : Fin a → α) :
    (fun i => τ (Fin.cast h.symm (Fin.cast h i))) = τ :=
  funext fun i => by simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PointOnChartComposition.isPoint_comp_of_isPointOn {n r' nB : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LocalTranslation p C r' nB) {E : Type u}
    [CommRing E] (g : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p C r' →+* E) (τ : ZeroSectionNbhdMap E nB) (prh : Localization.Away τL.h →+* Localization.Away τ.h)
    (hprh : prh.comp (algebraMap (MvPolynomial (Fin nB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p C r')) (Localization.Away τL.h)) =
      (algebraMap (MvPolynomial (Fin nB) E) (Localization.Away τ.h)).comp (MvPolynomial.map g))
    {ϖ : O} (s : E →+* O ⧸ Ideal.span {ϖ}) (sb : Localization.Away τ.h →+* O ⧸ Ideal.span {ϖ})
    (β : Fin nB → O) (h : IsPointOfBasicOpen τ s (fun c => Ideal.Quotient.mk _ (β c)) sb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMovePoint τL (s.comp g) β (sb.comp prh) := by
  refine ⟨fun e => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun hprh (MvPolynomial.C e)
    rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C] at h1
    rw [RingHom.comp_apply, h1, ← h.1]
    rfl
  · have h1 := RingHom.congr_fun hprh (MvPolynomial.X c)
    rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X] at h1
    rw [RingHom.comp_apply, h1]
    exact h.2 c

end PointOnChartComposition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PointOnChartComposition in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsOpenMovePointOnLinkedChart_of_basicOpen {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hC : ExistsOpenMoveToPointOfBasicOpen Vp Λ kb) (hL : LiftsTransferAlongChartIso Vp Λ) (hF : ReductionTransferToTorsorAlgebra Vp Λ kb) (hB : ReductionTransferFromTorsorAlgebra Vp Λ kb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsOpenMovePointOnLinkedChart Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V Tv r₀ L τ hp hX hG hπ hN hF0 hBase hLoc hAC hSemi hCy hStd
    hr₀ hTv hTauE P j' τ₀ ξ ξe ρ β ρB hlift hadm hξe hred hβ hom
  obtain ⟨pr, ε, hpr, hε, -, prh, hprh, htau⟩ := hTauE
  obtain ⟨hL1, hL2, hL3⟩ := hL t L.doubleChart.zc L.tauData.c L.eS L.hn L.ht L.hα L.hxs L.hA L.hσ
  have hϖ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial L.doubleChart.zc.C ξ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial L.tauData.c.C (fun i => ξ (Fin.cast L.hn i)) := hL3 ξ
  have hRed := hF red t FV TD ek F₀ N X' V L pr ε hpr hε j' ξ ξe _ ρ hred
  have hOm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PointOnChartComposition.isPoint_comp_of_isPointOn L.tauData.τL (ε.toRingHom.comp pr) τ prh hprh ρ ρB β hom
  obtain ⟨Q, hQ, hMove, jQ, τQ, hliftQ, hadmQ, hredQ⟩ :=
    hC red t F₀ N X' V L.doubleChart.P.numUnmatched L.doubleChart.R0 L.tauData hN hAC hStd hF0 hBase hLoc hSemi hCy P.1 (j'.comp L.eS.toRingHom)
      (fun i => τ₀ (Fin.cast L.hn i)) (fun i => ξ (Fin.cast L.hn i)) ξe _ (ρ.comp (ε.toRingHom.comp pr)) β
      (ρB.comp prh) P.2 hϖ ((hL1 P.1 j' τ₀).mp hlift) ((hL2 τ₀ ξ).mp hadm) hξe hRed hβ hOm
  refine ⟨⟨Q, hQ⟩, Relation.ReflTransGen.single (Or.inr hMove), jQ.comp L.eS.symm.toRingHom,
    fun i => τQ (Fin.cast L.hn.symm i), ?_, ?_, ?_⟩
  · refine (hL1 Q _ _).mpr ?_
    exact (congrArg₂ (fun j t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift L.tauData.c (AlgHom.id Λ KV) Q j t) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PointOnChartComposition.comp_symm_comp L.eS jQ)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PointOnChartComposition.fun_cast_symm_cast L.hn τQ)).mpr hliftQ
  · refine (hL2 _ ξ).mpr ?_
    exact (congrArg (fun t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp L.tauData.c.C t (fun i => ξ (Fin.cast L.hn i))) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PointOnChartComposition.fun_cast_symm_cast L.hn τQ)).mpr hadmQ
  · exact hB red t FV TD ek F₀ N X' V L pr ε τ prh hpr hε htau jQ ξ ξe _ ρB hredQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
