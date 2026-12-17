import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.ToricResolutionOfFFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.WallRelativeEquivalence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CharPReduction
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

theorem charP_ground_of_thick_fFinite (p : ℕ) [Fact p.Prime] (h : ∀ n, Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n) (m : ℕ) :
    Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalUniformizationThickOfDimLEOfCharP.{u} p m := by
  intro κ _ _ _ m' _
  have hr : ringExpChar κ = p := ringExpChar.eq κ p
  rw [hr]
  exact h m' κ ((Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius κ p).1 inferInstance)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
