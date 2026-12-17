import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormDecreaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.FunctionNormsUnderMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.IdealNormsWithinTubes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmallMoveInvariance
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jetMinorNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j I T N m ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm
  apply csSup_le'
  rintro r ⟨_, _, _, _, _, _, -, -, rfl⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jetBorderedMinorNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j I T N m ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm
  apply csSup_le'
  rintro r ⟨_, _, _, _, _, _, -, -, rfl⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltIdealNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (I : V.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  apply Real.sSup_le _ zero_le_one
  rintro r ⟨s, -, rfl⟩
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jet_invariants_of_functionNorm_eq_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (I : V.IdealSheafData) (T : Γ(V, ⊤)) (N h m : ℕ) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ j I T N ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j I T N h m = 1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant Vp χ j I T N h m = 1 := by
  have hG1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j I T N h m = 1 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant; rw [h1, one_pow, max_eq_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jetMinorNorm_le_one Vp χ j hD I T N m)]
  refine ⟨?_, hG1, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow; rw [h1, one_pow]; simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltIdealNorm_le_one Vp χ j hD I
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant; rw [hG1, h1, one_pow, mul_one, max_eq_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jetBorderedMinorNorm_le_one Vp χ j hD I T N m)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_invariant_under_small_move {p : ℕ} [Fact p.Prime] (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsDecreaseUnderSmallMove.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsStableUnderSmallMoves.{u} p := by
  intro E N h hN2 hN O _ _ _ Vp hAC hF1 χ j j' hP hP' hA hA' hS hUU hd
  have hfn := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_under_small_move Vp χ j j' E.boundaryFunction hP hP' hA hS N (by omega) hd
  by_cases hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction < 1
  · obtain ⟨hUU', h1, h2⟩ := hH E N h hN2 hN O Vp hAC hF1 χ j j' hP hP' hA hA' hS hUU hlt hfn hd
    obtain ⟨⟨τ, hL⟩, hD⟩ := hP
    obtain ⟨⟨τ', hL'⟩, hD'⟩ := hP'
    have hS' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j' j := fun s => by
      rw [← neg_sub, map_neg, Valuation.map_neg]; exact hS s
    have hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1 := by
      have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ N < 1 := pow_lt_one₀ (by positivity) hlt (by omega)
      have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) < 1 := lt_of_le_of_lt hd (by exact_mod_cast h1)
      exact_mod_cast this
    have hsym := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric Vp χ.n χ.S hAC χ.C j j' j' τ τ' τ' hL hL' hL' hS hS hdlt hdlt).1
    have hd' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j' j : ℝ) ≤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j' E.boundaryFunction ^ N : NNReal) : ℝ) := by
      rw [hsym, hfn]; exact hd
    obtain ⟨-, h1', h2'⟩ := hH E N h hN2 hN O Vp hAC hF1 χ j' j ⟨⟨τ', hL'⟩, hD'⟩ ⟨⟨τ, hL⟩, hD⟩ hA' hA hS' hUU'
      (hfn ▸ hlt) hfn.symm hd'
    exact ⟨hUU', le_antisymm h1 h1', le_antisymm h2 h2'⟩
  · have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction = 1 := le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_le_one Vp χ j hP.2 E.boundaryFunction) (not_lt.mp hlt)
    obtain ⟨-, hG1, hG2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jet_invariants_of_functionNorm_eq_one Vp χ j hP.2 E.I E.boundaryFunction N h (E.c - 1) h1
    obtain ⟨hU', hG1', hG2'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.jet_invariants_of_functionNorm_eq_one Vp χ j' hP'.2 E.I E.boundaryFunction N h (E.c - 1) (hfn.trans h1)
    exact ⟨hU', hG1'.trans hG1.symm, hG2'.trans hG2.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_decrease_under_small_move {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsDecreaseUnderSmallMoveWithinTube.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsDecreaseUnderSmallMove.{u} p := by
  intro E N h hN2 hN O _ _ _ Vp hAC hF1 χ j j' hP hP' hA hA' hS hUU hlt hfn hd
  have hU' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.idealNormWithinTube_under_small_move Vp hAC χ j j' hP hP' hS E.I E.boundaryFunction N (by omega) hUU hlt hfn hd
  exact ⟨hU', hG E N h hN2 hN O Vp hAC hF1 χ j j' hP hP' hA hA' hS hUU hlt hfn hd hU'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_invariant_under_small_move_of_decrease_within_tube {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsDecreaseUnderSmallMoveWithinTube.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsStableUnderSmallMoves.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_invariant_under_small_move (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_decrease_under_small_move hG)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_invariant_under_small_strict_move_of_decrease_within_tube {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsDecreaseUnderSmallMoveWithinTube.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsStableUnderSmallMovesOnStrictCharts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetInvariants_stable_on_strict_charts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetNorms_invariant_under_small_move_of_decrease_within_tube hG)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmallMoveInvariance
