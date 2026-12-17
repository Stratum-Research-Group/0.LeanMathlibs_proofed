import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormalityOfMonomialBlowup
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

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀) (V : PerfectCompleteValuation p O)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.seenAtPoint_of_seenOnBase {j : ℕ} {K' : Type u} [Field K'] [Algebra k K'] {F : EquivariantBoundaryVariety k K' j} {I J : IdealSheaf k K'}
    {w : LocalSeminorm k K'} (h : IsSeenMonomiallyAt F I J w) : IsDominatedByMonomials F I J w := by
  obtain ⟨R, ⟨hR, hG⟩, hc, T, hT⟩ := h
  exact ⟨R, hR, hG, hc, T, hT⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.seen_and_seen_symm_of_tower (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hMo : ModelProperties k) (hPt : ValuativePointProperties k) (hTo : UntiltPointHasSeminorm k tb)
    (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible k) (hConstOnBallOfDominated : TorusFrameHypotheses.ConstOnUnitBallOfDominatedByMonomials k V tb) (hDominatedOfConstOnBall : TorusFrameHypotheses.DominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary k V tb) (hBO : IsAdmissibleBase k p tb B) (hCP : TorusFrameHypotheses.ConstOnUnitBallOfPrincipal k V tb)
    (hConstOnUnitBall : TorusFrameHypotheses.ConstOnUnitBallOfRadiusTorsor k V tb) (hCy : UntiltFieldIsValued V) (hAC : MonicPolynomialsHaveRoots V) (hBE₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tb D.X2.F)
    (hT5 : UnitBallEqAfterLogStep (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb)) (hr₀ : 0 < r₀)
    {s₀ I m₀ : IdealSheaf k (T.Kf i)} {mt : IdealSheaf k D.K₂} (hs₀ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X s₀)
    (hIq : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I)
    (hm1 : IsCoherentIdeal (blowupLogRegularLocus (T.X' i).F s₀) m₀) (hm2 : (T.X' i).F.G.IsHomogeneousIdeal (blowupLogRegularLocus (T.X' i).F s₀) m₀)
    (hm3 : ∀ R ∈ blowupLogRegularLocus (T.X' i).F s₀, IsMonomialIdealAt (frameBoundaryIdeal (T.X' i).F) m₀ R)
    (hsnc : ∀ R ∈ normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R)
    (hV₀d : IsSncDomain (T.X' i).F (fun _ => True) (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀))
    {L : ℕ} (W : ℕ → PointSpace k D.K₂) (hSW : RadiusTorsorTower.IsCenterTowerStart D s₀ m₀ mt (W 0))
    (hOK : ∀ j ≤ L, RadiusTorsorTower.IsTowerLevel D V tb I (W 0) (W j)) (hst : ∀ j < L, RadiusTorsorTower.IsTowerStepWithLogBlowup D V tb I true (W 0) (W j) (W (j + 1)))
    {w : LocalSeminorm k (T.Kf i)} {w₂ : LocalSeminorm k D.K₂} (hwL : w ∈ (T.X' i).F.normSphere) (hw₂L : w₂ ∈ D.X2.F.normSphere) (hres : w₂.RestrictsTo w)
    (hcen : ∀ j ≤ L, ∃ R ∈ W j, w₂.IsCentredAt R)
    {sL sb : IdealSheaf k D.K₂} (hsL : D.X2.F.IsAdmissibleIdeal D.X2.F.X sL) (hsb : D.X2.F.IsAdmissibleIdeal D.X2.F.X sb)
    (hsLo : IsOpenSubspace (W L) (normalizedBlowup D.X2.F.X sL)) (hsbo : IsOpenSubspace (W 0) (normalizedBlowup D.X2.F.X sb))
    (hps : IsSeenMonomiallyAt (T.X' i).F s₀ I w) :
    IsDominatedByMonomials D.X2.F sL sb w₂ ∧ IsDominatedByMonomials D.X2.F sb sL w₂ := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hπ := isPrincipalAt_boundaryIdeal hB (T.X' i)
  obtain ⟨P, hP⟩ := hBE₂ w₂ ⟨hw₂L.1, idealNorm_boundaryIdeal_lt_one hw₂L⟩
  have hPi : ∀ j ≤ L, P ∈ boundaryPoints (Vp := V) (t := tb) D.X2.F (W j) := fun j hj => by
    obtain ⟨R, hR, hc⟩ := hcen j hj
    exact mem_boundaryPoints_of_liesOver_of_isCentredAt hw₂L hP hR hc
  have hv : ∀ j ≤ L, IsNormalVariety (W j) ∧ ToricExtension.LiesOver (W j) D.X2.F.X ∧ D.X2.F.G.IsCoveredByHomogeneousCharts (W j) :=
    fun j hj => isNormalVariety_liesOver_of_isTowerLevel D V hV hMo (hOK j hj) (nonempty_of_mem_points D V (hPi j hj))
  have hv0 := hv 0 (Nat.zero_le _)
  have hq := isAdmissibleIdeal_pullToTorsor_of_isNormalVariety D hB hV hI hPQ hr₀ hIq hv0.1 hv0.2.1 hv0.2.2
  obtain ⟨hmt1, hmt2, hmt3, hmt4, hW0⟩ := hSW
  have hP0 : P ∈ boundaryPoints (Vp := V) (t := tb) D.X2.F
      (normalizedBlowup (radiusTorsor (T.X' i).F (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) mt) := by
    rw [← hW0]
    exact hPi 0 (Nat.zero_le _)
  have hCT' := hConstOnUnitBall (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) mt I w w₂ P hr₀
    D.rad hπ hV₀d hmt1 hmt2 hmt3 hmt4 hIq hwL hw₂L hres
    (fun Q hQo hQp => hConstOnBallOfDominated (T.Kf i) i (T.X' i).F s₀ I m₀ w Q hs₀ hIq hm1 hm2 hm3 hsnc hwL (seenAtPoint_of_seenOnBase hps) hQo hQp)
    hP hP0
  rw [← hW0] at hCT'
  have h0 : IsConstOnUnitBall D.X2.F (W 0) (W 0) (pullback (W 0) (RadiusTorsorTower.pullToTorsor D I)) P :=
    constantOnDisc_congr (fun R hR => (hI.pull_self hv0.1 hq.1 hR).symm) hCT'
  have hch := constOn_and_unitBall_invariant_along_tower D V hB hV hI hMo hPt hTo hPQ hCy hAC hT5 hr₀ hIq W hOK hst hPi h0 L le_rfl
  have hvL := hv L le_rfl
  obtain ⟨RL, hRL, hcL⟩ := hcen L le_rfl
  obtain ⟨R0, hR0, hc0⟩ := hcen 0 (Nat.zero_le _)
  have hsncL := (hOK L le_rfl).2.1.2.1
  have hsnc0 := (hOK 0 (Nat.zero_le _)).2.1.2.1
  exact ⟨isDominatedByMonomials_of_unitDisc_subset V hN hPt hTo hCy hDominatedOfConstOnBall hCP (D.X2.pEq.trans hBO.1) (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hB hBO.2.1 D.X2) (isPrincipalAt_boundaryIdeal hB D.X2) hsL hsb hsLo hsbo hsncL hsnc0 hvL.1 hv0.1 hvL.2.1 hv0.2.1 hw₂L
      hRL hcL hR0 hc0 hP (hPi L le_rfl) (hPi 0 (Nat.zero_le _)) (fun Q hQ => (hch.2 Q).1 hQ),
    isDominatedByMonomials_of_unitDisc_subset V hN hPt hTo hCy hDominatedOfConstOnBall hCP (D.X2.pEq.trans hBO.1) (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hB hBO.2.1 D.X2) (isPrincipalAt_boundaryIdeal hB D.X2) hsb hsL hsbo hsLo hsnc0 hsncL hv0.1 hvL.1 hv0.2.1 hvL.2.1 hw₂L
      hR0 hc0 hRL hcL hP (hPi 0 (Nat.zero_le _)) (hPi L le_rfl) (fun Q hQ => (hch.2 Q).2 hQ)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
