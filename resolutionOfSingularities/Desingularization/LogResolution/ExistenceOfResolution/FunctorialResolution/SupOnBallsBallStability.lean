import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusOfCloseBalls
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsBallStability
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.supOnBallsIdeal_ballStable (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealBallStable.{u} p := by
  intro s X I D J hJ
  obtain ⟨hIcl, hsupp, hform⟩ := hJ
  refine ⟨hIcl, hsupp, ?_⟩
  intro O _ _ _ Vp hAC hF χ L γ hχ j j' hj hj' hc hd
  rw [hform O Vp hAC hF χ L γ hχ j hj, hform O Vp hAC hF χ L γ hχ j' hj']
  obtain ⟨hR, hball⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_of_close Vp hAC hχ hj hj' hc (by exact_mod_cast hd)
  rw [hR]
  congr 2
  ext r
  constructor
  · rintro ⟨j₁, h1, h2, h3, rfl⟩
    obtain ⟨h4, h5⟩ := (hball j₁ h1).2 ⟨h2, by exact_mod_cast h3⟩
    exact ⟨j₁, h1, h4, by exact_mod_cast h5, rfl⟩
  · rintro ⟨j₁, h1, h2, h3, rfl⟩
    obtain ⟨h4, h5⟩ := (hball j₁ h1).1 ⟨h2, by exact_mod_cast h3⟩
    exact ⟨j₁, h1, h4, by exact_mod_cast h5, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsBallStability
