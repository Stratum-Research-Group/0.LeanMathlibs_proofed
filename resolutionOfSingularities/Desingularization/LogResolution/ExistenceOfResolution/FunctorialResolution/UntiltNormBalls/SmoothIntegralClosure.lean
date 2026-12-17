import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltNormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackIntegralClosure.isLocallyNoetherian_variety (p : ℕ) [Fact p.Prime] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) :
    IsLocallyNoetherian V.X := by
  have := V.lft
  exact LocallyOfFiniteType.isLocallyNoetherian V.s

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.integrally_closed_ideal_sheaf_smooth_pullback (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.IntegrallyClosedSmoothPullback.{u} p := by
  intro V R f hf I hI
  have := hf
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackIntegralClosure.isLocallyNoetherian_variety p V
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth f I hI

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
