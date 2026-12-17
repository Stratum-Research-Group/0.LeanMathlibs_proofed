import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CubeTowerDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerPropertiesAtRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LeafDomainDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerLeaves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem towerPropertiesAtRadiusTorsor_of_existsCommonStableModel (hFN : FiniteNormalization k) (hT0 : InitialTorsorConditionOnTorusFrames k p κ red sb tb φ) (hRadiusTorsorOverSnc : RadiusTorsorOverSncDomain k p κ red sb tb φ)
    (hG1 : StableExtensionAtLevel.HasStableExtensionAtEveryLevel k p κ red sb tb φ) (hUp : BaseBoundaryVariety.StablePullbackToRadiusTorsor k p κ red sb tb φ) (hLa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k)
    (hLb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hD2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor k) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular k p red sb tb φ)
    (hRadiusTorsorFrame : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k tb) (hD3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup k tb)
    (hT6 : FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O]
      [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F), BaseGermAxioms V tb B T →
      IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B → ∀ (i r₀ : ℕ) (D : RadiusTorsorTower.RadiusTorsorFrame T i r₀),
        StablePrincipalization.ExistsCommonStableModelOverOpen D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb) κ) : RadiusTorsorTower.TowerPropertiesAtRadiusTorsor k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hAx hGV hOK i r₀ D
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  obtain ⟨h7, hDescentOpenOfOpen, hDescentOpenInLogBlowup⟩ := RadiusVariableDescent.descentAtRadiusVariable_and_descentOpen_of_radiusTorsor k p κ red sb tb φ hFN hD2 hTor hG1 hRadiusTorsorFrame hD3 hBR K O V B T hAx hGV hOK i r₀ D
  exact ⟨BaseBoundaryVariety.radiusTorsorResolutionIsDomain_of_frobeniusLiftBase k p κ red sb tb φ hT0 hRadiusTorsorOverSnc hG1 hUp hLa hLb (ModelAxioms.chartAxioms k) (ModelAxioms.gradingProperties k) (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) (ModelAxioms.krullDomainProperty k)
    (ModelAxioms.normalizationFinite k) (ModelAxioms.idealSheafProperties k) (ModelAxioms.normalizedBlowupProperties k) hBR K O V B T hAx hGV hOK i r₀ D, hT6 hBR K O V B T hAx hGV hOK i r₀ D,
    h7, hDescentOpenOfOpen, hDescentOpenInLogBlowup⟩

theorem existsDominatingIdealsOnCubeTower_of_tower (hFN : FiniteNormalization k) (hS : DescentDomains.ExistsLeafDomains k p κ red sb tb φ) (hSt : RadiusTorsorTower.TowerStartExists k p κ red sb tb φ)
    (hStep : RadiusTorsorTower.TowerStepExists k p κ red sb tb φ) (hEnd : RadiusTorsorTower.PrincipalizationOfLongTower k p κ red sb tb φ) (hPS : SeenOfLogBlowup k tb) : ExistsDominatingIdealsOnCubeTower k p κ red sb tb φ :=
  DescentDomains.baseGeometry_of_towerLeaves hFN hS (RadiusTorsorTower.descentDomainsOfLeafDomains k p κ red sb tb φ hSt hStep hEnd) hPS

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
