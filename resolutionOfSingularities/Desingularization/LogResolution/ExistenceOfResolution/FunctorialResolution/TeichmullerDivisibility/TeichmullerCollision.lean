import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.DivisibilityModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.ColoringsFromTeichmullerDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.PowerSeriesEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.TeichmullerCollision

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.teichmuller_divisibility (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.DivisorsOfTeichmuller.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL a ha d hd hdvd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -, hG, -⟩ := hL
  obtain ⟨τ₀, hlift⟩ := hj.1
  obtain ⟨h, hΦ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries Vp χ.n χ.S χ.C j τ₀ Jg hlift hG
  have hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ κ.N) (χ.C.equation p) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ₀ i ^ χ.C.α i) (MvPowerSeries.rescale (fun _ => j Tl ^ κ.N) h) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom, RingHom.comp_apply, hΦ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.rescale_phi_comm]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.teichmuller_divisibility_model Vp _ _ _ hF hlift.2.2 a ha d hd hdvd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.teichmuller_collision_of_tau_condition (p : ℕ) [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.TeichmullerUnitFactorization.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.VanishingColumnsDivisible.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisors.boundaryColoring_of_divisorsOfTeichmuller p hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.teichmuller_divisibility p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.teichmuller_collision (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.VanishingColumnsDivisible.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.teichmuller_collision_of_tau_condition p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.teichmuller_unit_factorization p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerDivisibility.TeichmullerCollision
