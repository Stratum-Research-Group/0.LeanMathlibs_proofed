import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.TeichmullerBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.FiniteGenerationOfComap
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.fg_comap_ideal_top {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {R : Type u} [CommRing R] [IsLocalRing R]
    (l : Spec (CommRingCat.of R) ⟶ X.V) (K : X.V.IdealSheafData) :
    ((K.comap l).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R)).FG := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData X
  obtain ⟨_, ⟨W, hW, rfl⟩, hmem, -⟩ := X.V.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (l.base (IsLocalRing.closedPoint R))) isOpen_univ
  have hle : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R : (Spec (CommRingCat.of R)).affineOpens) : (Spec (CommRingCat.of R)).Opens) ≤
      l ⁻¹ᵁ W := by
    intro y _
    exact ((IsLocalRing.specializes_closedPoint y).map l.continuous).mem_open W.isOpen hmem
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE K l ⟨W, hW⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R) hle]
  have : IsNoetherianRing Γ(X.V, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  exact Ideal.FG.map (IsNoetherian.noetherian (K.ideal ⟨W, hW⟩)) _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.FiniteGenerationOfComap
