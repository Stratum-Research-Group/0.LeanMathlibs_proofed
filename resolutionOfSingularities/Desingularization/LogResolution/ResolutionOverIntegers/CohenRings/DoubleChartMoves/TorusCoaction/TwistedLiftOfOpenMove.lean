import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedLiftPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedLiftReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.LinkedChartPointOfBasicOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ReductionTransferTorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.LiftTransferAlongChartIso
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusTwistInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularityReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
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

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

namespace TwistedMoveLift

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.isChartLift_of_forall_eq {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {nt : ℕ} {t : Fin nt → k}
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : PointSpace k K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {ι : K →ₐ[k] K'} {P : UntiltPoint Vp k K' t}
    {j : c.S →+* WittVector p O} {τ τ' : Fin c.n → O} (h : ∀ i, τ i = τ' i) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι P j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι P j τ' := by
  have e : τ = τ' := funext h
  subst e
  exact hL

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.isAdmissible_of_forall_eq {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {τ τ' ξ : Fin n → O} (h : ∀ i, τ i = τ' i)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp C τ ξ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp C τ' ξ :=
  fun i hi => (hA i hi).trans (congrArg Vp.v (h i))

end TwistedMoveLift

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsTwistedLiftOfOpenMove {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] :
    OpenMoves.ExistsTwistedLiftOfOpenMove Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V Tv r₀ KY _ _ Y hp hS hN hF hB hC hH hr hT
    a P P' j' τ₀ ξ ξe ρ hmove hlift hξ hξe hadm hred
  obtain ⟨⟨_, _, e, s, φ, hW⟩, -, -, -, hFVG, -, -, -, -, hAC, hSemi⟩ := hS
  have hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.StandardPointConstructionHyp Λ p kb K₀ KV F₀ N X' V O Vp := ⟨hN, hAC, hH, hB, hSemi, hC⟩
  have hNV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hW (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p kb Λ red e nt s t φ hW)
  obtain ⟨pr, ε, hpr, hε, -, prh, hprh, htau⟩ := Y.isTau a
  obtain ⟨hL1, hL2, hL3⟩ := liftsTransferAlongChartIso Vp Λ t (Y.L a).doubleChart.zc (Y.L a).tauData.c (Y.L a).eS (Y.L a).hn
    (Y.L a).ht (Y.L a).hα (Y.L a).hxs (Y.L a).hA (Y.L a).hσ
  have hRed := reductionTransferToTorsorAlgebra Vp Λ kb red t FV TD ek F₀ N X' V (Y.L a) pr ε hpr hε j' ξ ξe _ ρ hred
  obtain ⟨β, c, hβ, hc, Q₀, jP', τP', hLP', hξ0, hR0, hv0, hη0, hcore⟩ :=
    TwistedMoveLift.exists_twistedLift_reductionEq_of_isMove hW (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent.existsLiftNearOfMemBallOfSeparated Λ) hNV hs (Y.L a).tauData.toWeakerDatum (hL3 ξ) (ρ.comp (ε.toRingHom.comp pr)) P.2.1 ((hL1 P.1 j' τ₀).mp hlift)
      ((hL2 τ₀ ξ).mp hadm) hξe hRed hmove
  refine ⟨β, c, hβ, hc, ?_⟩
  intro ρB hom Q jQ τQ hliftQ hadmQ hredQ 𝒢 hσ jc hjc
  have hom' := PointOnChartComposition.isPoint_comp_of_isPointOn (Y.L a).tauData.τL (ε.toRingHom.comp pr) (Y.τ a) prh hprh ρ ρB β hom
  have hRedQ := reductionTransferToTorsorAlgebra Vp Λ kb red t FV TD ek F₀ N X' V (Y.L a) pr ε hpr hε jQ ξ ξe _ _ hredQ
  have hkey : (ρB.comp (Y.τ a).tau).comp (ε.toRingHom.comp pr) = (ρB.comp prh).comp (Y.L a).tauData.τL.tau :=
    RingHom.ext fun e => by simp only [RingHom.comp_apply]; exact congrArg ρB (htau e)
  rw [hkey] at hRedQ
  have hL'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) P'.1 (jP'.comp (Y.L a).eS.symm.toRingHom)
      (fun i => τP' (Fin.cast (Y.L a).hn.symm i)) :=
    (hL1 P'.1 _ _).mpr ((congrArg₂ (fun j t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (Y.L a).tauData.c (AlgHom.id Λ KV) P'.1 j t)
      (PointOnChartComposition.comp_symm_comp (Y.L a).eS jP') (PointOnChartComposition.fun_cast_symm_cast (Y.L a).hn τP')).mpr hLP')
  obtain ⟨jT, hjT, hLjT⟩ := TwistedMoveLift.exists_twisted_isLift 𝒢
    (fun i => Units.map (WittVector.teichmuller p : O →* WittVector p O) (c i)⁻¹) hL''.2.1
  have hjT' : ∀ u s, s ∈ 𝒢.𝒜 u → jT s = (teichmullerCharacter p (fun k => (c k)⁻¹) u : WittVector p O) *
      (jP'.comp (Y.L a).eS.symm.toRingHom) s := hjT
  have hChartLift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q₀ jT
      (fun i => τP' (Fin.cast (Y.L a).hn.symm i)) :=
    TwistedMoveLift.isChartLift_of_twisted_isLift (Y.L a).doubleChart.zc X'.F.G (hFVG ▸ (Y.L a).doubleChart.gradedStrictChart.1) 𝒢 (hFVG ▸ hσ) hC hξ0 (fun k => (c k)⁻¹)
      hR0 hv0 hη0 hL'' hjT' hLjT
  have h1 := (hL1 Q₀ jT (fun i => τP' (Fin.cast (Y.L a).hn.symm i))).mp hChartLift
  have hLT' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (Y.L a).tauData.c (AlgHom.id Λ KV) Q₀ (jT.comp (Y.L a).eS.toRingHom) τP' := by
    exact TwistedMoveLift.isChartLift_of_forall_eq (fun i => congrArg τP' (Fin.ext rfl)) h1
  obtain ⟨hadmP', hEQ⟩ := hcore (ρB.comp prh) hom' (jQ.comp (Y.L a).eS.toRingHom)
    (fun i => τQ (Fin.cast (Y.L a).hn i)) ((hL1 Q.1 jQ τQ).mp hliftQ).2.1 ((hL2 τQ ξ).mp hadmQ) hRedQ _ hLT'
  have hEQ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq (Y.L a).doubleChart.zc.C jQ jT (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial (Y.L a).doubleChart.zc.C ξ) :=
    (TwistedMoveLift.reductionEq_comp_ringEquiv_iff (Y.L a).doubleChart.zc.C (Y.L a).tauData.c.C (Y.L a).eS (Y.L a).hn (Y.L a).ht (Y.L a).hxs).mp hEQ
  refine ⟨jP'.comp (Y.L a).eS.symm.toRingHom, fun i => τP' (Fin.cast (Y.L a).hn.symm i), hL'', ?_, ?_⟩
  · refine (hL2 _ ξ).mpr ?_
    exact TwistedMoveLift.isAdmissible_of_forall_eq (fun i => congrArg τP' (Fin.ext rfl)) hadmP'
  · refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.reductionEqTorusTwistInvariantOfIsLift Vp (Y.L a).doubleChart.zc.n (Y.L a).doubleChart.zc.S (Y.L a).doubleChart.zc.C l 𝒢 c jQ jT jc
      (jP'.comp (Y.L a).eS.symm.toRingHom) _ _ _ hliftQ.2.1 hLjT ?_).mp hEQ'
    intro u s hs
    refine ⟨hjc u s hs, ?_⟩
    rw [hjT' u s hs, ← mul_assoc, TwistedMoveLift.teichmuller_mul_teichmullerCharacter_inv, one_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
