import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseGeometryOfTower
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {eb nb : ℕ} {sb : Fin eb → k} {tb : Fin nb → k} {φ : k →+* k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains.towerConstruction_of_towerLeaves (hFN : FiniteNormalization k) (hS : ExistsLeafDomains k p κ red sb tb φ) (hT : DescentDomainsOfLeafDomains k p κ red sb tb φ) (hPS : SeenOfLogBlowup k tb) : ExistsDescentDomainsOnCubeTower k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hAx hGV hOK i n s₀ I ψn ψd s Dn Dd a' a U₀ U hs₀ hI' hψn hψd hs hDn hDd ha
    hU₀ hU h1 h2 h3
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have : FaithfulSMul k (T.Kf i) := faithfulSMul_of_isScalarTower (K := K) (T.Kf i)
  obtain ⟨m₀, e₀, e, Vl, Ol, hL⟩ :=
    hS hBR K O V B T hAx hGV hOK i n s₀ ψn ψd s Dn Dd a U₀ U hs₀ hψn hψd hs hU₀ hU h1 h2 h3
  obtain ⟨hm1, hm2, hm3, -, -, hm4, -⟩ := id hL
  obtain ⟨t₀, t, D₀, D, ht₀, ht, hD₀, hD, hP₀, hP, hc₀, h3g, hcl⟩ :=
    hT hBR K O V B T hAx hGV hOK i n s₀ I ψn ψd s Dn Dd a' a U₀ U m₀ e₀ e Vl Ol hs₀ hI' hψn hψd hs hDn hDd ha
      hU₀ hU h1 h2 h3 hL
  refine ⟨t₀, t, D₀, D, ht₀, ht, hD₀, hD, hP₀, hP, hc₀, fun w hw hsI => ?_, hcl⟩
  obtain ⟨m', h1', h2', h3', R, hRDominates, hRn, hc⟩ := h3g w hw hsI
  exact isSeenMonomiallyAt_of_isDominatedByMonomials (hPS (T.Kf i) i (T.X' i).F (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hOK.2.1 _) (TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) _) s₀ t₀ m₀ m' R w (idealCondition_of_stableOnTower hs₀) (idealCondition_of_stableOnTower ht₀) hm1 hm2 hm3
    hm4 h1' h2' h3' hRn (hD₀ hRDominates) (hU₀ hw) hc)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains.baseGeometry_of_towerLeaves (hFN : FiniteNormalization k) (hS : ExistsLeafDomains k p κ red sb tb φ)
    (hT : DescentDomainsOfLeafDomains k p κ red sb tb φ) (hPS : SeenOfLogBlowup k tb) : ExistsDominatingIdealsOnCubeTower k p κ red sb tb φ :=
  baseGeometry_of_towerConstruction hFN (towerConstruction_of_towerLeaves hFN hS hT hPS)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DescentDomains
