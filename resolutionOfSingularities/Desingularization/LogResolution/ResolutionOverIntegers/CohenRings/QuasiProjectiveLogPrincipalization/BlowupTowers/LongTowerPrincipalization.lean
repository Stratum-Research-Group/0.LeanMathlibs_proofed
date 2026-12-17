import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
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

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀) (V : PerfectCompleteValuation p O)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.isAdmissibleIdeal_pullToTorsor_of_isNormalVariety (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible k) (hr₀ : 0 < r₀)
    {I : IdealSheaf k (T.Kf i)} (hIq : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I) {W : PointSpace k D.K₂} (hWv : IsNormalVariety W)
    (hWX : ToricExtension.LiesOver W D.X2.F.X) (hWi : D.X2.F.G.IsCoveredByHomogeneousCharts W) : D.X2.F.IsAdmissibleIdeal W (RadiusTorsorTower.pullToTorsor D I) := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hπ := isPrincipalAt_boundaryIdeal hB (T.X' i)
  obtain ⟨hq1, hq2⟩ := hPQ (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ I D.rad hπ hr₀ hIq
  have h := isAdmissibleIdeal_pullback hB hV hI D.X2.F.var hWv hWX (liesOver_self _) D.X2.F.inv hWi hq1
  exact isAdmissibleIdeal_congr h (fun R hR => hq2 R (PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hWv hR) (hWX R hR))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.isPrincipalAt_pullUp_of_longTower (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hMo : ModelProperties k) (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible k)
    (hT4 : PrincipalAfterTowerOfLogSteps (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb) κ) (hEK : EquivarianceIsPreserved (Vp := V) (t := tb) D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb))
    (hAC : MonicPolynomialsHaveRoots V) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) (hr₀ : 0 < r₀)
    {I : IdealSheaf k (T.Kf i)} (hIq : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X I) {M L : ℕ} (hL : r₀ * M + 1 ≤ L)
    (hM : ∀ Wm W : PointSpace k D.K₂, D.X2.F.IsBlowupModel Wm → IsOpenSubspace W Wm →
      ∀ P ∈ boundaryPoints (Vp := V) (t := tb) D.X2.F W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X D.X2.F.π P ^ M ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (RadiusTorsorTower.pullToTorsor D I) P)
    (kp : Bool) (Vb : PointSpace k D.K₂) (W : ℕ → PointSpace k D.K₂) (h0 : W 0 = Vb)
    (hOK : ∀ j ≤ L, RadiusTorsorTower.IsTowerLevel D V tb I Vb (W j)) (hst : ∀ j < L, RadiusTorsorTower.IsTowerStepWithLogBlowup D V tb I kp Vb (W j) (W (j + 1))) :
    ∀ R ∈ W L, IsPrincipalAt (pullToExtension (T.X' i).F.X I) R := by
  subst h0
  intro R hR
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨R0, hR0, hd0⟩ := (hOK L le_rfl).1 R hR
  obtain ⟨⟨Wm, hWm, hVW⟩, -, hinv0, -⟩ := (hOK 0 (Nat.zero_le _)).2.1
  have hWv := isNormalVariety_of_isOpenSubspace hV hMo hWm hVW ⟨R0, hR0⟩
  obtain ⟨⟨WmL, hWmL, hVWL⟩, -⟩ := (hOK L le_rfl).2.1
  have hWLv := isNormalVariety_of_isOpenSubspace hV hMo hWmL hVWL ⟨R, hR⟩
  have hTpe : ∀ R' ∈ W 0, pullback (W 0) (RadiusTorsorTower.radiusVarIdeal D) R' = RadiusTorsorTower.radiusVarIdeal D R' := fun R' hR' => by
    rw [PullbackUnderDomination.pullback_eq_spanIn_of_dominates hV hWv.1 subset_rfl (PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hWv.1 hR') hR' (dominates_refl R')]
    exact spanIn_spanIn _ _
  have hwinT := windowHypothesis_congr (hOK 0 (Nat.zero_le _)).2.1 hTpe
  have hq := isAdmissibleIdeal_pullToTorsor_of_isNormalVariety D hB hV hI hPQ hr₀ hIq hWv.1 hWv.2 hinv0
  have hex : ∀ j, ∃ (Ij Jj mmj : IdealSheaf k D.K₂) (Dj : ℕ) (Wj : PointSpace k D.K₂), j < L →
      StablePrincipalization.IsTowerLevel D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (W j) Wj (pullback (W 0) (RadiusTorsorTower.radiusVarIdeal D)) (pullback (W 0) (RadiusTorsorTower.pullToTorsor D I)) Ij Jj Dj ∧
      IsRegularSncLogBlowupStep D.X2.F Wj (W (j + 1)) mmj ∧ ∀ R ∈ W (j + 1), IsPrincipalAt (pullback (W j) Jj) R := by
    intro j
    by_cases hj : j < L
    · obtain ⟨Ij, Jj, mmj, Dj, Wj, h1, h2, h3, h4, h5, h6, -⟩ := hst j hj
      exact ⟨Ij, Jj, mmj, Dj, Wj, fun _ => ⟨h1, ⟨⟨h2, h3, h4, h5⟩, (hOK (j + 1) hj).2.1.2.1⟩, h6⟩⟩
    · exact ⟨fun _ => ∅, fun _ => ∅, fun _ => ∅, 0, ∅, fun h => absurd h hj⟩
  choose Is Js mms Ds Ws hIs using hex
  have hP := hT4 hAC hBoundedSeminormsArePullbacks hEK W Ws Is Js mms Ds (RadiusTorsorTower.radiusVarIdeal D) (RadiusTorsorTower.pullToTorsor D I) r₀ M L hwinT hq (hM Wm (W 0) hWm hVW) hL
    (fun j hj => hIs j hj) R hR
  obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominates_of_isUnitRadiusQuotient (hOK 0 (Nat.zero_le _)).2.2.1 hR0
  have hlR := PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hWLv.1 hR
  have hlR0 := PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hWv.1 hR0
  change IsPrincipalAt (pullback (W 0) (pullToExtension (T.X' i).F.X I)) R at hP
  obtain ⟨g, hg⟩ := hP
  exact ⟨g, (pullback_pullToExtension (J := I) hV hI (T.X' i).F.var hWv.1 hR0 hlR hd0 (isLocalSubalgebra_comapBase hlR) (isLocalSubalgebra_comapBase hlR0)
    hR₁ hd₁).symm.trans hg⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
