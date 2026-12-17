import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StartIdealPrincipalOverTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower
universe u
open Classical

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀) (V : PerfectCompleteValuation p O)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.of_stableLogStepSequence (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hMo : ModelProperties k) (hPt : ValuativePointProperties k) (hTo : UntiltPointHasSeminorm k tb)
    (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k tb) (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible k) (hConstOnUnitBallOfDominated : TorusFrameHypotheses.ConstOnUnitBallOfDominatedByMonomials k V tb) (hDominatedOfConstOnBall : TorusFrameHypotheses.DominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary k V tb) (hBO : IsAdmissibleBase k p tb B)
    (hCP : TorusFrameHypotheses.ConstOnUnitBallOfPrincipal k V tb) (hConstOnUnitBallOfRadiusTorsor : TorusFrameHypotheses.ConstOnUnitBallOfRadiusTorsor k V tb) (hTO : TorusFrameHypotheses.RadiusTorsorDominatesBase k) (hLC : TorusFrameHypotheses.NormalizedBlowupCompOnRadiusTorsor k tb)
    (hT4 : PrincipalAfterTowerOfLogSteps (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb) κ) (hT5 : UnitBallEqAfterLogStep (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb))
    (hT1 : RadiusHypothesisPersists (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb))
    (hEK : EquivarianceIsPreserved (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb))
    (hDescentOpenInLogBlowup : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenInLogBlowup (T.X' i).F D.X2.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i)))
    (hCy : UntiltFieldIsValued V) (hAC : MonicPolynomialsHaveRoots V) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) (hBE₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tb D.X2.F)
    {n : ℕ} {s₀ I ψn ψd m₀ e₀ : IdealSheaf k (T.Kf i)} {e : Fin n → IdealSheaf k (T.Kf i)} {Vl Ol : Fin n → PointSpace k (T.Kf i)}
    {Dn Dd : ℕ} {a' a : ℝ} {U₀ : Set (LocalSeminorm k (T.Kf i))} {U : Fin n → Set (LocalSeminorm k (T.Kf i))}
    {M : ℕ} {lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂} {mt : IdealSheaf k D.K₂} {L : ℕ} {d : ℕ → LogBlowupTower.TowerLevel (k := k) D.K₂ n}
    {x : ℕ → ℝ} (hs₀ : IsStableOnCube V tb B T i s₀) (hI' : IsStableOnCube V tb B T i I) (hU0L : U₀ ⊆ (T.X' i).F.normSphere)
    (hLD : DescentDomains.IsLeafDomainData V tb B T i n s₀ ψn ψd Dn Dd a U₀ U m₀ e₀ e Vl Ol)
    (hC : RadiusTorsorTower.TorsorLiftConditions D V tb I U₀ U M lift) (hSW : RadiusTorsorTower.IsCenterTowerStart D s₀ m₀ mt (d 0).W0) (hL : r₀ * M + 1 ≤ L) (hxL : x L = a')
    (hInv : ∀ j ≤ L, RadiusTorsorTower.TowerInvariant D V tb I ψn ψd Dn Dd U₀ U lift (x j) (d 0) (d j))
    (hStep : ∀ j < L, RadiusTorsorTower.IsTowerStep D V tb I (d 0) (d j) (d (j + 1))) (hne : (d L).W0.Nonempty) :
    ExistsRefinedDescentSpaces D V tb s₀ I ψn ψd m₀ Dn Dd a' U₀ U lift := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hπ := isPrincipalAt_boundaryIdeal hB (T.X' i)
  have hr₀ : 0 < r₀ := hC.1
  have hIq := DescentDomains.idealCondition_of_stableOnTower hI'
  have hs₀q := DescentDomains.idealCondition_of_stableOnTower hs₀
  have hOK0 : ∀ j ≤ L, RadiusTorsorTower.IsTowerLevel D V tb I (d 0).W0 (d j).W0 := fun j hj => (hInv j hj).1
  have hOKl : ∀ l, ∀ j ≤ L, RadiusTorsorTower.IsTowerLevel D V tb I ((d 0).W l) ((d j).W l) := fun l j hj => ((hInv j hj).2.1 l).1
  have hst0 : ∀ j < L, RadiusTorsorTower.IsTowerStepWithLogBlowup D V tb I true (d 0).W0 (d j).W0 (d (j + 1)).W0 := fun j hj => (hStep j hj).1
  have hstl : ∀ l, ∀ j < L, RadiusTorsorTower.IsTowerStepWithLogBlowup D V tb I false ((d 0).W l) ((d j).W l) ((d (j + 1)).W l) :=
    fun l j hj => (hStep j hj).2 l
  have hpr0 := isPrincipalAt_pullUp_of_longTower D V hB hV hI hMo hPQ hT4 hEK hAC hBoundedSeminormsArePullbacks hr₀ hIq hL hC.2.2 true (d 0).W0
    (fun j => (d j).W0) rfl hOK0 hst0
  have hprl := fun l => isPrincipalAt_pullUp_of_longTower D V hB hV hI hMo hPQ hT4 hEK hAC hBoundedSeminormsArePullbacks hr₀ hIq hL hC.2.2 false ((d 0).W l)
    (fun j => (d j).W l) rfl (hOKl l) (hstl l)
  obtain ⟨Rn, hRn⟩ := hne
  obtain ⟨Rb, hRb, -⟩ := (hOK0 L le_rfl).1 Rn hRn
  have hLev := exists_admissibleLevel_family D V (hOK0 L le_rfl) (hOK0 0 (Nat.zero_le _)) (fun l => hOKl l L le_rfl) ⟨Rn, hRn⟩
    ⟨Rb, hRb⟩ hpr0 hprl
  have hV0 : towerLeafFamily D (d L).W0 (d 0).W0 (fun l => (d L).W l) 0 = (d L).W0 := rfl
  have hV1 : towerLeafFamily D (d L).W0 (d 0).W0 (fun l => (d L).W l) (0 : Fin (n + 1)).succ = (d 0).W0 := rfl
  have hVl : ∀ l, ((d L).W l).Nonempty → towerLeafFamily D (d L).W0 (d 0).W0 (fun l => (d L).W l) l.succ.succ = (d L).W l :=
    fun l h => by rw [family_succ_succ, if_pos h]
  generalize towerLeafFamily D (d L).W0 (d 0).W0 (fun l => (d L).W l) = Vs at hLev hV0 hV1 hVl
  choose Vb hLOK hLne hLpr using hLev
  have hId : ∀ j, ∃ J, D.X2.F.IsAdmissibleIdeal D.X2.F.X J ∧ IsOpenSubspace (Vs j) (normalizedBlowup D.X2.F.X J) := fun j => by
    obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVW⟩, -⟩ := (hLOK j).2.1
    exact ⟨J, hJ, hVW⟩
  choose Is hIs hIso using hId
  obtain ⟨Vst, hVst1, hVst2, hVst3⟩ := hEQ D.K₂ (i + 1) D.X2.F (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hB hBO.2.1 D.X2) (n + 1) Is Vs (fun j =>
    ⟨hIs j, hIso j, hLne j, (hLOK j).2.1.2.2.1, (hLOK j).2.1.2.1⟩)
  choose mm hmm1 hmm2 hmm3 hVste hsncs using hVst1
  have hrf := fun j => isNormalVariety_normalizedBlowup_of_isMonomialIdealAt D V hB hV hI hN hMo hAC hT1 hEK (hLOK j) (hLne j) (hmm1 j) (hmm2 j) (hmm3 j)
    (by rw [← hVste j]; exact hsncs j)
  have hne1 : ∀ l : Fin n, l.succ.succ ≠ (0 : Fin (n + 1)).succ :=
    fun l h => Fin.succ_ne_zero l (Fin.succ_injective _ h)
  refine ⟨Vst 0, fun l => Vst l.succ.succ, fun h => ?_, fun R hR => ?_, fun w hw => ?_, fun w hw hps => ?_,
    fun l => ⟨fun h => ?_, fun R hR => ?_, fun w hw => ?_, fun w hw hlg => ?_⟩⟩
  · rw [hVste 0] at h ⊢; exact (hrf 0).2.2.1 h
  · rw [hVste 0] at hR
    refine ⟨(hrf 0).2.2.2.1 I (hLpr 0 (Fin.succ_ne_zero _).symm) R hR, ?_⟩
    obtain ⟨-, -, -, he₀, hV₀o, hsnc, hV₀i, -⟩ := hLD
    have h1 : ToricExtension.LiesOver (Vs 0) (d 0).W0 := by rw [hV0]; exact fun R hR => (hOK0 L le_rfl).1 R hR
    have h2 : ToricExtension.LiesOver (normalizedBlowup (Vs 0) (mm 0)) (d 0).W0 := liesOver_trans (hrf 0).2.2.2.2.2 h1
    rw [hSW.2.2.2.2] at h2
    exact isPrincipalAt_pullUp_startIdeal_over_torsor D hB hV hI hN hTO hr₀ hs₀q hV₀o (DescentDomains.idealCondition_of_stableOnTower he₀) hsnc hV₀i (hrf 0).1 h2 R hR
  · obtain ⟨R, hR, hc⟩ := (hInv L le_rfl).2.2.2.1 w hw
    rw [hVste 0]
    exact (hrf 0).2.2.2.2.1 (lift w) (hC.2.1 w (Or.inl hw)).1.1 R (by rw [hV0]; exact hR) hc
  · have hwL := hU0L hw
    obtain ⟨hw₂L, hres⟩ := hC.2.1 w (Or.inl hw)
    have hcen : ∀ j ≤ L, ∃ R ∈ (d j).W0, (lift w).IsCentredAt R := fun j hj => (hInv j hj).2.2.2.1 w hw
    obtain ⟨hm1, hm2, hm3, he₀, hV₀o, hsnc, hV₀i, hV₀e, hV₀c, -⟩ := hLD
    obtain ⟨RV, hRV, -⟩ := hV₀c w hw
    have hV₀d : IsSncDomain (T.X' i).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i)) (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) :=
      ⟨⟨normalizedBlowup (T.X' i).F.X e₀, ⟨e₀, DescentDomains.idealCondition_of_stableOnTower he₀, rfl⟩, hV₀o⟩, ⟨RV, hRV⟩, hsnc, hV₀i, hV₀e⟩
    have hV₀dT : IsSncDomain (T.X' i).F (fun _ => True) (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) :=
      ⟨hV₀d.1, hV₀d.2.1, hsnc, hV₀i, trivial⟩
    obtain ⟨hPSa, hPSb⟩ := seen_and_seen_symm_of_tower D V hB hV hI hN hMo hPt hTo hPQ hConstOnUnitBallOfDominated hDominatedOfConstOnBall hBO hCP hConstOnUnitBallOfRadiusTorsor hCy hAC hBE₂ hT5 hr₀ hs₀q hIq
      hm1 hm2 hm3 hsnc hV₀dT (fun j => (d j).W0) hSW hOK0 hst0 hwL hw₂L hres hcen (hIs 0)
      (hIs (0 : Fin (n + 1)).succ) (by rw [← hV0]; exact hIso 0) (by rw [← hV1]; exact hIso _) hps
    obtain ⟨R0, hR0, hc0⟩ := hcen L le_rfl
    obtain ⟨Rb', hRb', hcb⟩ := hcen 0 (Nat.zero_le _)
    obtain ⟨RC, ⟨hRC0, hRC1⟩, hcC⟩ := hVst3 (0 : Fin (n + 1)).succ (lift w) hw₂L
      (mem_tube_of_mem_normSphere hw₂L (by rw [hV0]; exact hR0) hc0) (mem_tube_of_mem_normSphere hw₂L (by rw [hV1]; exact hRb') hcb) hPSa hPSb
    obtain ⟨hO1, hO2, hOinv⟩ := hVst2 (0 : Fin (n + 1)).succ
    have hVb : Vs (0 : Fin (n + 1)).succ =
        normalizedBlowup (radiusTorsor (T.X' i).F (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) mt := hV1.trans hSW.2.2.2.2
    have hq1 := hmm1 (0 : Fin (n + 1)).succ
    have hq2 := hmm2 (0 : Fin (n + 1)).succ
    have hq3 := hmm3 (0 : Fin (n + 1)).succ
    rw [hVb] at hq1 hq2 hq3
    obtain ⟨m'', hm''1, hm''2, hm''3, hm''e⟩ := hLC (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀
      (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) mt (mm _) (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hB hBO.2.1 (T.X' i)) hr₀ D.rad hπ hV₀dT hSW.1 hSW.2.1 hSW.2.2.1 hSW.2.2.2.1
      hq1 hq2 hq3
    have hVst1e : Vst (0 : Fin (n + 1)).succ =
        normalizedBlowup (radiusTorsor (T.X' i).F (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) m'' := by
      rw [hm''e, hVste, hVb]
    have hsn := hsncs (0 : Fin (n + 1)).succ
    rw [hVst1e] at hsn
    obtain ⟨m', hm'1, hm'2, hm'3, hm'o⟩ := hDescentOpenInLogBlowup (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) D.Tt r₀ m''
      (Vst 0 ∩ Vst (0 : Fin (n + 1)).succ) hV₀d hπ hr₀ D.rad hm''1 hm''2 hm''3 hsn
      ⟨fun R hR => by rw [← hVst1e]; exact hO2.1 hR, hO2.2⟩ ⟨RC, hRC0, hRC1⟩ hOinv
    exact ⟨_, hO1, hOinv, ⟨RC, ⟨hRC0, hRC1⟩, hcC⟩, m', hm'1, hm'2, hm'3, hm'o⟩
  · beta_reduce at h ⊢; rw [hVste] at h ⊢; exact (hrf _).2.2.1 h
  · beta_reduce at hR; rw [hVste] at hR; exact (hrf _).2.2.2.1 I (hLpr _ (hne1 l)) R hR
  · obtain ⟨R, hR, hc⟩ := ((hInv L le_rfl).2.2.2.2 l).1 w hw
    have hl := hVl l ⟨R, hR⟩
    show ∃ R ∈ Vst l.succ.succ, (lift w).IsCentredAt R
    rw [hVste]
    exact (hrf _).2.2.2.2.1 (lift w) (hC.2.1 w (Or.inr ⟨l, hw⟩)).1.1 R (by rw [hl]; exact hR) hc
  · have hlg' : logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ x L := by rw [hxL]; exact hlg
    obtain ⟨R, hR, hc⟩ := ((hInv L le_rfl).2.2.2.2 l).2 w hw hlg'
    obtain ⟨hOc0, hOcl, -⟩ := (hInv L le_rfl).2.2.1 l
    have hRl : R ∈ (d L).W l := hOcl.1 hR
    have hl := hVl l ⟨R, hRl⟩
    have hRa : R ∈ Vs 0 := by rw [hV0]; exact hOc0.1 hR
    have hRb : R ∈ Vs l.succ.succ := by rw [hl]; exact hRl
    have hG : IsLogRegular (pullback D.X2.F.X D.X2.F.π) R := isLogRegular_of_isStrictNormalCrossingsPrincipal ((hLOK 0).2.1.2.1 R hRa)
    have hpa : IsDominatedByMonomials D.X2.F (Is 0) (Is l.succ.succ) (lift w) := isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt (hIs 0) (hIs _)
      ((hIso 0).1 hRa) hG hc ((hN.var D.X2.F.var (hIs _).1).2.2.1 R ((hIso _).1 hRb))
    have hpb : IsDominatedByMonomials D.X2.F (Is l.succ.succ) (Is 0) (lift w) := isDominatedByMonomials_of_isPrincipalAt hV hI hN hPt (hIs _) (hIs 0)
      ((hIso _).1 hRb) (isLogRegular_of_isStrictNormalCrossingsPrincipal ((hLOK _).2.1.2.1 R hRb)) hc
      ((hN.var D.X2.F.var (hIs 0).1).2.2.1 R ((hIso 0).1 hRa))
    obtain ⟨hw₂L, -⟩ := hC.2.1 w (Or.inr ⟨l, hw⟩)
    obtain ⟨RC, hRC, hcC⟩ := hVst3 l.succ.succ (lift w) hw₂L (mem_tube_of_mem_normSphere hw₂L hRa hc) (mem_tube_of_mem_normSphere hw₂L hRb hc)
      hpa hpb
    obtain ⟨hO1, -, hOinv⟩ := hVst2 l.succ.succ
    exact ⟨_, hO1, Set.inter_subset_right, hOinv, RC, hRC, hcC⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
