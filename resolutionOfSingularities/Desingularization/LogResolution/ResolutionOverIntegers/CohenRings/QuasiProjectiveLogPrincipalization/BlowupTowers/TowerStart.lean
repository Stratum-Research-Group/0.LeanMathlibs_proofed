import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.InitialTowerLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerPropertiesAtRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.towerStartExists (hFN : FiniteNormalization k) (hInst : RadiusTorsorTower.TowerPropertiesAtRadiusTorsor k p κ red sb tb φ) (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k tb) (hTL : RadiusTorsorAtLevel.ExistsUniformLiftToRadiusTorsor k)
    (hPS : SeenOnCommonLogResolution k tb) (hUU : TorusFrameHypotheses.RadiusQuotientIsUnitOverTorsor k) (hTO : TorusFrameHypotheses.RadiusTorsorDominatesBase k) (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible k)
    (hPL : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O), TorusFrameHypotheses.ExistsBoundaryPowLeOnRadiusTorsor k V tb)
    (hExistsRadiusTorsorAtLevel : RadiusTorsorAtLevel.ExistsRadiusTorsorAtLevel k p κ red sb tb φ) (hUp : BaseBoundaryVariety.StablePullbackToRadiusTorsor k p κ red sb tb φ) (hEK : RadiusTorsorAtLevel.EquivariancePreservedOnRadiusTorsors k p κ red sb tb φ) (hRadiusTorsorOverSncDomain : RadiusTorsorOverSncDomain k p κ red sb tb φ)
    (hNormalizedBlowupComp : TorusFrameHypotheses.NormalizedBlowupCompOnRadiusTorsor k tb) : RadiusTorsorTower.TowerStartExists k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hGB hGV hBO i n s₀ I ψn ψd s Dn Dd a U₀ U m₀ e₀ e Vl Ol hs₀ hI hψn hψd hs
    hDn hDd hU₀ hU hps0 hpsl hlg hLD
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have : RadiusTorsorAtLevel.TorsorPullbackAxioms k := ⟨hUU, hTO, hPQ⟩
  have hAC := hGV.1
  have hCy := hGV.2.2.1
  obtain ⟨r₀, hr, D, htr, hQP2, hQP⟩ := hExistsRadiusTorsorAtLevel hBR K O V B T hGB hGV hBO i
  have := RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.faithfulSMul_extensionField D
  have := RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.faithfulSMul_field T i
  have hπ := TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) (T.X' i)
  obtain ⟨lift, hlift⟩ := hTL (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ hr D.rad hπ
  have hIq := RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isAdmissibleIdeal_of_isStableOnCube hI
  obtain ⟨M, hM⟩ := hPL O V (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ I D.rad hπ hr hIq
  have hOpenSubspaceCovered : ∀ W : PointSpace k D.K₂, (∃ Wm, D.X2.F.IsBlowupModel Wm ∧ IsOpenSubspace W Wm) → D.X2.F.G.IsCoveredByHomogeneousCharts W →
      RadiusTorsorTower.IsTorsorEquivariant D V tb W → RadiusTorsorTower.IsTorsorStableOn D V tb W (pullback W (RadiusTorsorTower.pullToTorsor D I)) := fun W ⟨Wm, hWm, hWo⟩ hinv heqv =>
    RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isTorsorStableOn_pullback_pullToTorsor D hCy (hUp hBR K O V B T hGB hGV hBO i r₀ D I hI) hπ hr hIq hWm hWo hinv heqv
  obtain ⟨mt, d₀, hSW, hInv⟩ := RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.exists_initialLevel_satisfying_invariant D hBR hBO
    (radiusHypothesisPersists_of_chartAxioms D.X2.F _ _ (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) (ModelAxioms.idealSheafProperties k) (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k)
      (dimAddPDegreeDescendsAllFrames_of_finiteNormalization k p κ red sb tb φ hFN hBR D.K₂ (i + 1) D.X2.F (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 D.X2))) (hInst hBR K O V B T hGB hGV hBO i r₀ D).1 hEQ hPS hRadiusTorsorOverSncDomain hNormalizedBlowupComp
    (hEK hBR K O V B T hGB hGV hBO i r₀ D hAC) hOpenSubspaceCovered hAC hQP hQP2 hπ hr htr lift hlift hψn hψd hU₀ hU hLD
  refine ⟨r₀, D, M, lift, mt, d₀, ⟨hr, fun w hw => ?_, hM⟩, hSW, hInv⟩
  rcases hw with hw | ⟨l, hw⟩
  · exact ⟨(hlift w (hU₀ hw)).1, (hlift w (hU₀ hw)).2.1⟩
  · exact ⟨(hlift w (hU l hw)).1, (hlift w (hU l hw)).2.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
