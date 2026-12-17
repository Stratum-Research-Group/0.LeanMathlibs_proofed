import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedLiftNear
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TeichmullerCharacterReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NearIffReductionEq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedPiecesValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionEqOfFactor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ClosedBallNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.reductionEq_of_mem_span {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O} {ϖ₁ ϖ₂ : O}
    (h : ϖ₁ ∈ Ideal.span {ϖ₂}) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C j j' ϖ₁) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq C j j' ϖ₂ := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 h
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · exact Ideal.span_singleton_le_span_singleton.2 (Dvd.intro_left y rfl) (hE.1 s)
  · refine Ideal.span_singleton_le_span_singleton.2 ?_ (hE.2 i hi)
    exact ⟨y, by ring⟩

section
variable {k K K' : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {Vp : PerfectCompleteValuation p O}

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift.exists_twistedLift_reductionEq_of_isMove {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}
    (hW : FrobeniusLiftBase k p κ red s t φ) (hBS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hNV : NormalizedBlowupIsVariety k)
    {F₀ : InvertibleBoundaryVariety k K 0 p t} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'}
    (hs : StandardPointConstructionHyp k p κ K K' F₀ N X' V O Vp) {r' : ℕ} {R : Subalgebra k K'} (D : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R)
    {P P' : UntiltPoint Vp k K' t} {jP : D.c.S →+* WittVector p O} {τP ξ : Fin D.c.n → O} {ξe : Fin r' → O} {ϖ : O}
    (hϖ : ϖ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial D.c.C ξ) (ρ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p D.c.C r' →+* O ⧸ Ideal.span {ϖ}) (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V)
    (hChartLiftP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P jP τP) (hadm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp D.c.C τP ξ) (hξe : ∀ e, Vp.v (ξe e) = 1)
    (hred : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsReduction D.c.C jP ξ ξe ϖ ρ) (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P P' true) :
    ∃ (β : Fin D.cB.n → O) (c : Fin l → Oˣ), (∀ b, Vp.v (β b) < 1) ∧ (∀ i, Vp.v ((c i : O) - 1) < 1) ∧
    ∃ (Q₀ : UntiltPoint Vp k K' t) (jP' : D.c.S →+* WittVector p O) (τP' : Fin D.c.n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') P' jP' τP' ∧ Q₀.ξ = P'.ξ ∧
      (∀ u f, f ∈ X'.F.G.pc u → (f ∈ Q₀.R ↔ f ∈ P'.R)) ∧ (∀ u f, f ∈ X'.F.G.pc u → Q₀.seminorm f = P'.seminorm f) ∧
      (∀ u f, f ∈ X'.F.G.pc u → ∀ (h : f ∈ P'.R) (h₀ : f ∈ Q₀.R) (x : WittVector p O),
        P'.η ⟨f, h⟩ = algebraMap (UntiltRing Vp P'.ξ) (UntiltField Vp P'.ξ) (Ideal.Quotient.mk _ x) →
        Q₀.η ⟨f, h₀⟩ = algebraMap (UntiltRing Vp Q₀.ξ) (UntiltField Vp Q₀.ξ)
          (Ideal.Quotient.mk _ ((teichmullerCharacter p (fun k => (c k)⁻¹) u : WittVector p O) * x))) ∧
      ∀ ρB : Localization.Away D.τL.h →+* O ⧸ Ideal.span {ϖ}, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMovePoint D.τL ρ β ρB →
      ∀ (jQ : D.c.S →+* WittVector p O) (τQ : Fin D.c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp D.c.C jQ τQ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp D.c.C τQ ξ →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsReduction D.c.C jQ ξ ξe ϖ (ρB.comp D.τL.tau) →
      ∀ jQ₀ : D.c.S →+* WittVector p O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id k K') Q₀ jQ₀ τP' →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp D.c.C τP' ξ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq D.c.C jQ jQ₀ ϖ := by
  have hN : 1 ≤ N := hs.1
  have hAC : MonicPolynomialsHaveRoots Vp := hs.2.1
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨β, c, hβ, hc, Q₀, jP', jT, τP', hLP', hτ', hTwistedLift, hξ0, hR0, hv0, hη0, hrig⟩ := exists_twistedLift_near_of_isMove hW hBS hNV hs D hP hChartLiftP hM
  refine ⟨β, c, hβ, hc, Q₀, jP', τP', hLP', hξ0, hR0, hv0, hη0, ?_⟩
  intro ρB hom jQ τQ hLQ hadmQ hredQ jQ₀ hLQ₀
  subst hϖ
  have hBaseChartLift := isChartLift_baseChart_comp D hChartLiftP
  obtain ⟨jβ, hmv, -, hdist, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveLiftExists Vp D.cB.n D.cB.S hAC D.cB.C N (jP.comp D.B.L.Φ) _ β hN
    hBaseChartLift.2.1 (fun b => (hβ b).le)
  obtain ⟨jQ₁, τQ₁, hL₁, hS₁, hadm₁, hred₁⟩ := D.pt hAC jP τP ξ ξe β ρ ρB hChartLiftP.2.1 hadm hξe
    (fun b => (hβ b).le) hred hom jβ hmv hdist
  obtain ⟨hsc01, hd01⟩ := hrig jβ jQ₁ τQ₁ hmv hdist hL₁ hS₁
  have hE1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq D.c.C jQ₁ jQ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial D.c.C ξ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry.reductionEq_of_comp_factor_eq Vp D.c.C le_rfl hLQ hadmQ hred₁ hredQ rfl
  have hπ : Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial D.c.C ξ) = Vp.v (∏ i, τP i ^ D.c.C.α i) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ReductionBallValuation.v_admissibleMonomial_eq Vp hadm
  have hadm00 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp D.c.C τP' τP' := fun i _ => rfl
  have hR1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.nearIffReductionEq Vp D.c.n D.c.S hAC D.c.C jT jQ₁ τP' τQ₁ τP' (∏ i, τP' i ^ D.c.C.α i) hTwistedLift.2.1 hL₁ hadm00
    le_rfl hTwistedLift.2.1.2.2
  obtain ⟨hadm1', hE2⟩ := hR1.mp ⟨hsc01, by rw [hτ']; exact hd01⟩
  have hadmP' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp D.c.C τP' ξ := fun i hi => (hadm₁ i hi).trans (hadm1' i hi).symm
  have hmem : (∏ i, τP' i ^ D.c.C.α i) ∈ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial D.c.C ξ} :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices.mem_span_singleton_of_v_le Vp (by rw [hτ', hπ])
  have hE2' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq D.c.C jT jQ₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial D.c.C ξ) := reductionEq_of_mem_span D.c.C hmem hE2
  have hsc00 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D.c.C jT jQ₀ :=
    isNear_of_sub_mem_span_definingEquation Vp fun s => by rw [span_definingEquation_eq_span_untiltGenerator hC hLQ₀]; exact sub_mem_span_untiltGenerator_of_isChartLift hC hTwistedLift hLQ₀ s
  have hd00 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.c.C jT jQ₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.c.C jT jT :=
    chartDistance_congr_right Vp D.c.C hTwistedLift.2.1 (by rw [span_definingEquation_eq_span_untiltGenerator hC hLQ₀, span_definingEquation_eq_span_untiltGenerator hC hTwistedLift])
      (fun s => by rw [span_definingEquation_eq_span_untiltGenerator hC hTwistedLift]; exact sub_mem_span_untiltGenerator_of_isChartLift hC hTwistedLift hLQ₀ s)
  have hR1' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.nearIffReductionEq Vp D.c.n D.c.S hAC D.c.C jT jQ₀ τP' τP' τP' (∏ i, τP' i ^ D.c.C.α i) hTwistedLift.2.1
    hLQ₀.2.1 hadm00 le_rfl hTwistedLift.2.1.2.2
  obtain ⟨-, hE3⟩ := hR1'.mp ⟨hsc00, by rw [hd00, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.dist_self]; exact zero_le⟩
  have hE3' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ReductionEq D.c.C jT jQ₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial D.c.C ξ) := reductionEq_of_mem_span D.c.C hmem hE3
  have hϖ1 : Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial D.c.C ξ) < 1 := by rw [hπ]; exact hChartLiftP.2.1.2.2
  exact ⟨hadmP', reductionEq_trans D.c.C (reductionEq_symm Vp D.c.C hϖ1 (reductionEq_trans D.c.C hE2' hE1)) hE3'⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedMoveLift
