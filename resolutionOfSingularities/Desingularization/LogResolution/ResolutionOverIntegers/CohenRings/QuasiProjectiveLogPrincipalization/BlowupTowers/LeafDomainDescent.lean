import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerLevelInterpolation
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.descentDomainsOfLeafDomains_of_start_step_principalization (hS : TowerStartExists k p κ red sb tb φ) (hSt : TowerStepExists k p κ red sb tb φ) (hE : PrincipalizationOfLongTower k p κ red sb tb φ) : DescentDomains.DescentDomainsOfLeafDomains k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hAx hGV hOK i n s₀ I ψn ψd s Dn Dd a' a U₀ U m₀ e₀ e Vl Ol hs₀ hI hψn hψd hs
    hDn hDd ha hU₀ hU h1 h2 h3 hLD
  obtain ⟨r₀, D, M, lift, mt, d₀, hC, hW0, hInv⟩ :=
    hS hBR K O V B T hAx hGV hOK i n s₀ I ψn ψd s Dn Dd a U₀ U m₀ e₀ e Vl Ol hs₀ hI hψn hψd hs hDn hDd hU₀ hU
      h1 h2 h3 hLD
  obtain ⟨hx0, hxL, hxd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.ChainInterpolation.interpolationLevels_spec a' a (r₀ * M + 1) ha (Nat.succ_pos _)
  obtain ⟨d, hd0, hdI, hdS⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower.ChainInterpolation.exists_chain_of_forall_step
    (fun y e => RadiusTorsorTower.TowerInvariant D V tb I ψn ψd Dn Dd U₀ U lift y d₀ e) (RadiusTorsorTower.IsTowerStep D V tb I d₀)
    (fun j : ℕ => a - (a - a') * j / ((r₀ * M + 1 : ℕ) : ℝ)) d₀
    (by rw [show a - (a - a') * ((0 : ℕ) : ℝ) / ((r₀ * M + 1 : ℕ) : ℝ) = a from hx0]; exact hInv)
    (fun j e he => hSt hBR K O V B T hAx hGV hOK i n I ψn ψd Dn Dd U₀ U r₀ D M lift d₀ e _ _ hI hψn hψd hDn hDd
      hC (hxd j) he) (r₀ * M + 1)
  subst hd0
  exact hE hBR K O V B T hAx hGV hOK i n s₀ I ψn ψd s Dn Dd a' a U₀ U m₀ e₀ e Vl Ol r₀ D M lift mt (r₀ * M + 1) d
    (fun j : ℕ => a - (a - a') * j / ((r₀ * M + 1 : ℕ) : ℝ)) hs₀ hI hψn hψd hs hDn hDd ha hU₀ hU h1 h2 h3 hLD hC hW0
    le_rfl hx0 hxL (fun j _ => hxd j) hdI hdS

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.descentDomainsOfLeafDomains (hS : TowerStartExists k p κ red sb tb φ) (hSt : TowerStepExists k p κ red sb tb φ) (hE : PrincipalizationOfLongTower k p κ red sb tb φ) : DescentDomains.DescentDomainsOfLeafDomains k p κ red sb tb φ :=
  descentDomainsOfLeafDomains_of_start_step_principalization k p κ red sb tb φ hS hSt hE

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower
