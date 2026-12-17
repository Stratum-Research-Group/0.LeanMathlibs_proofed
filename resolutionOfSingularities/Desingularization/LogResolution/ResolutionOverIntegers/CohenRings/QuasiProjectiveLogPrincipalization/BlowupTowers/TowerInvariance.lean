import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LongTowerPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.isNormalVariety_liesOver_of_isTowerLevel (hV : VarietyProperties k) (hMo : ModelProperties k) {I : IdealSheaf k (T.Kf i)} {Vb W : PointSpace k D.K₂}
    (h : RadiusTorsorTower.IsTowerLevel D V tb I Vb W) (hne : W.Nonempty) :
    IsNormalVariety W ∧ ToricExtension.LiesOver W D.X2.F.X ∧ D.X2.F.G.IsCoveredByHomogeneousCharts W := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨⟨Wm, hWm, hVW⟩, -, hinv, -⟩ := h.2.1
  have hvo := isNormalVariety_of_isOpenSubspace hV hMo hWm hVW hne
  exact ⟨hvo.1, hvo.2, hinv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.nonempty_of_mem_points {j : ℕ} {F : EquivariantBoundaryVariety k D.K₂ j} {A : PointSpace k D.K₂} {P : UntiltPoint V k D.K₂ tb}
    (h : P ∈ boundaryPoints (Vp := V) (t := tb) F A) : A.Nonempty := by
  obtain ⟨⟨-, -, ⟨R, hR, -⟩, -⟩, -⟩ := h
  exact ⟨R, hR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.constOn_and_unitBall_invariant_along_tower (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hMo : ModelProperties k) (hPt : ValuativePointProperties k) (hTo : UntiltPointHasSeminorm k tb)
    (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible k) (hCy : UntiltFieldIsValued V) (hAC : MonicPolynomialsHaveRoots V)
    (hT5 : UnitBallEqAfterLogStep (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb)) (hr₀ : 0 < r₀)
    {I : IdealSheaf k (T.Kf i)} (hIq : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I) {L : ℕ} (W : ℕ → PointSpace k D.K₂)
    (hOK : ∀ j ≤ L, RadiusTorsorTower.IsTowerLevel D V tb I (W 0) (W j)) (hst : ∀ j < L, RadiusTorsorTower.IsTowerStepWithLogBlowup D V tb I true (W 0) (W j) (W (j + 1)))
    {P : UntiltPoint V k D.K₂ tb} (hP : ∀ j ≤ L, P ∈ boundaryPoints (Vp := V) (t := tb) D.X2.F (W j))
    (h0 : IsConstOnUnitBall D.X2.F (W 0) (W 0) (pullback (W 0) (RadiusTorsorTower.pullToTorsor D I)) P) :
    ∀ j ≤ L, IsConstOnUnitBall D.X2.F (W j) (W j) (pullback (W 0) (RadiusTorsorTower.pullToTorsor D I)) P ∧
      ∀ Q, InUnitBall (frameBoundaryIdeal D.X2.F) (W j) P Q ↔ InUnitBall (frameBoundaryIdeal D.X2.F) (W 0) P Q := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hv : ∀ j ≤ L, IsNormalVariety (W j) ∧ ToricExtension.LiesOver (W j) D.X2.F.X ∧ D.X2.F.G.IsCoveredByHomogeneousCharts (W j) :=
    fun j hj => isNormalVariety_liesOver_of_isTowerLevel D V hV hMo (hOK j hj) (nonempty_of_mem_points D V (hP j hj))
  have hv0 := hv 0 (Nat.zero_le _)
  have hq := isAdmissibleIdeal_pullToTorsor_of_isNormalVariety D hB hV hI hPQ hr₀ hIq hv0.1 hv0.2.1 hv0.2.2
  intro j
  induction j with
  | zero => intro _; exact ⟨h0, fun _ => Iff.rfl⟩
  | succ j ih =>
    intro hj
    have hjl : j ≤ L := Nat.le_of_succ_le hj
    obtain ⟨ihc, ihb⟩ := ih hjl
    obtain ⟨Ij, Jj, mmj, Dj, Wj, hts, h2, h3, h4, h5, -, hkeep⟩ := hst j hj
    obtain ⟨hnb, hk⟩ := hkeep rfl
    have hqi : D.X2.F.IsAdmissibleIdeal (W j) (pullback (W 0) (RadiusTorsorTower.pullToTorsor D I)) :=
      isAdmissibleIdeal_pullback hB hV hI hv0.1 (hv j hjl).1 (fun R hR => (hOK j hjl).1 R hR) hv0.2.1 hv0.2.2 (hv j hjl).2.2 hq
    obtain ⟨hball, hc3⟩ := hT5 hAC (W j) Wj (W (j + 1)) (pullback (W 0) (RadiusTorsorTower.radiusVarIdeal D)) (pullback (W 0) (RadiusTorsorTower.pullToTorsor D I)) Ij Jj mmj r₀
      Dj (hOK j hjl).2.1 hqi hts hnb ⟨⟨h2, h3, h4, h5⟩, (hOK (j + 1) hj).2.1.2.1⟩ hk P (hP (j + 1) hj) ihc
    refine ⟨fun Q hQ => ?_, fun Q => (hball Q).trans (ihb Q)⟩
    obtain ⟨R', hR', hsg, hmon⟩ := hQ
    have hov : ToricExtension.LiesOver (W (j + 1)) (W j) := by
      rw [h5, hnb]; exact liesOver_trans (liesOver_normalizedBlowup _ _) (liesOver_normalizedBlowup _ _)
    have hvj := hv j hjl
    have hvj1 := hv (j + 1) hj
    rw [untiltIdealNorm_pullback_eq_of_over V hPt hTo hCy hv0.1 hvj.1 hvj1.1 (fun R hR => (hOK j hjl).1 R hR)
        (fun R hR => (hOK (j + 1) hj).1 R hR) hov hq.1 hR' hsg.2.1,
      untiltIdealNorm_pullback_eq_of_over V hPt hTo hCy hv0.1 hvj.1 hvj1.1 (fun R hR => (hOK j hjl).1 R hR)
        (fun R hR => (hOK (j + 1) hj).1 R hR) hov hq.1 hR' hsg.1]
    exact hc3 Q ⟨R', hR', hsg, hmon⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
