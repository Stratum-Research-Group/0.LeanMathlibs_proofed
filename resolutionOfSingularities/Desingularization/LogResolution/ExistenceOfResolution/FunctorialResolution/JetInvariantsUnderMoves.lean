import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ElementaryBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormDecreaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmallMoveInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantsUnderMoves
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetInvariants_halfMove (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsDecreaseUnderSmallMoveWithinTube.{u} p := by
  intro E N h hN2 hN O _ _ _ Vp hAC _ χ j j' hP hP' _ _ hS _ hlt hfn hd _
  set t := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction with ht
  have hdN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' ≤ t ^ N := by exact_mod_cast hd
  have hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1 := lt_of_le_of_lt hdN (pow_lt_one₀ zero_le hlt (by omega))
  have hom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j' E.I E.boundaryFunction N (E.c - 1) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j E.I E.boundaryFunction N (E.c - 1)) (t ^ N) := by
    apply csSup_le'
    rintro r ⟨Jg', Tl, g, rr', ss', f, hdec', -, rfl⟩
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.elementary_bounds Vp hAC χ j j' hP hP' hS hdlt E.I E.boundaryFunction N (E.c - 1) hN2 hdN Jg' Tl g rr' ss' hdec').1 f
  have hth : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j' E.I E.boundaryFunction N (E.c - 1) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j E.I E.boundaryFunction N (E.c - 1))
      (max (t ^ (N - 1) * t ^ N) (t ^ N * max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j E.I E.boundaryFunction N (E.c - 1)) (t ^ N))) := by
    apply csSup_le'
    rintro r ⟨Jg', Tl, g, rr', ss', f, hdec', -, rfl⟩
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.elementary_bounds Vp hAC χ j j' hP hP' hS hdlt E.I E.boundaryFunction N (E.c - 1) hN2 hdN Jg' Tl g rr' ss' hdec').2 f
  have ht1 : t ≤ 1 := hlt.le
  have hpowN : t ^ N ≤ t ^ (h + 1) := pow_le_pow_of_le_one zero_le ht1 (by omega)
  have hpowN1 : t ^ (N - 1) ≤ t ^ (h + 1) := pow_le_pow_of_le_one zero_le ht1 (by omega)
  have hG1ge : t ^ (h + 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) := le_max_right _ _
  have hjOm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j E.I E.boundaryFunction N (E.c - 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) := le_max_left _ _
  have hG1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j' E.I E.boundaryFunction N h (E.c - 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant
    rw [hfn]
    exact max_le (hom.trans (max_le_max le_rfl hpowN)) (le_max_right _ _)
  refine ⟨hG1, ?_⟩
  have hG2r : t ^ N * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) :=
    le_max_right _ _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant
  rw [hfn]
  refine max_le (hth.trans (max_le (le_max_left _ _) (max_le ?_ ?_))) ?_
  · calc t ^ (N - 1) * t ^ N = t ^ N * t ^ (N - 1) := mul_comm _ _
      _ ≤ t ^ N * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j E.I E.boundaryFunction N h (E.c - 1) :=
        mul_le_mul_of_nonneg_left (hpowN1.trans hG1ge) zero_le
      _ ≤ _ := le_max_right _ _
  · exact (mul_le_mul_of_nonneg_left (max_le hjOm (hpowN.trans hG1ge)) zero_le).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonneg_left hG1 zero_le).trans (le_max_right _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetInvariants_move (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsStableUnderSmallMovesOnStrictCharts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_invariant_under_small_strict_move_of_decrease_within_tube (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetInvariants_halfMove p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantsUnderMoves
