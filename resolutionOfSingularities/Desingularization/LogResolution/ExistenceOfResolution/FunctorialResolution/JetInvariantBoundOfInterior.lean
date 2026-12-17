import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundedInteriorJetInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormMonotonicityAcrossCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmallMoveInvariance
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantBoundOfInterior
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetInvariantBound_of_interiorBound {p : ℕ} [Fact p.Prime] (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantsBoundedInterior.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsMonotoneAcrossCharts.{u} p := by
  intro V s π ι B hV I T hπ N h m hN O _ _ _ Vp χ₁ χ₂ j₁ j₂ hs1 hs2 hc1 hc2 ht1 ht2 hS hU1 hU2
  have hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₁ j₁ T = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ₂ j₂ T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetChartIndependence.functionNorm_eq_of_sameUntiltPoint Vp χ₁ χ₂ j₁ j₂ hS T
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ₁ j₁ I T N m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ₂ j₂ I T N h m ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ₁ j₁ I T N m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant Vp χ₂ j₂ I T N h m := by
    rcases lt_or_eq_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_le_one Vp χ₁ j₁ hc1.2 T) with hlt | heq
    · exact hL V s π B hV I T hπ N h m hN O Vp χ₁ χ₂ j₁ j₂ hs1 hs2 hc1 hc2 ht1 ht2 hS hU1 hU2 hlt
    · obtain ⟨-, e1, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jet_invariants_of_functionNorm_eq_one Vp χ₂ j₂ hc2.2 I T N h m (hT ▸ heq)
      rw [e1, e2]
      exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jetMinorNorm_le_one Vp χ₁ j₁ hc1.2 I T N m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jetBorderedMinorNorm_le_one Vp χ₁ j₁ hc1.2 I T N m⟩
  have hG1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ₁ j₁ I T N h m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ₂ j₂ I T N h m := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant
    refine max_le key.1 ?_
    rw [hT]
    exact le_max_right _ _
  refine ⟨hG1, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant
  refine max_le key.2 ?_
  rw [hT]
  exact le_trans (mul_le_mul_of_nonneg_left hG1 zero_le) (le_max_right _ _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantBoundOfInterior
