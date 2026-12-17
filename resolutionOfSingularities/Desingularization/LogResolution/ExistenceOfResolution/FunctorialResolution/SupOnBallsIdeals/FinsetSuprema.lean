import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.PowerSuprema
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SameUntiltPointBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SupremaOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.LargeRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.FinsetSuprema
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_finset_sup (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (I : V.IdealSheafData) (H : Finset χ.S)
    (hH : Ideal.span (H : Set χ.S) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (I.comap χ.c)).comap (Ideal.Quotient.mk _)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ j I =
      ((H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l))) h : ℝ≥0) : ℝ) := by
  classical
  set r := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) with hr
  have hbdd : ∀ h, BddAbove {x : ℝ≥0 | ∃ (j' : χ.S →+* WittVector p O) (τ₀' : Fin χ.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j' τ₀' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (χ.C.equation p)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' ≤ r ∧ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' h)} :=
    fun h => ⟨1, by rintro _ ⟨_, _, -, -, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltNorm_le_one Vp _ _⟩
  have hbdd' : BddAbove {r' : ℝ | ∃ j' : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) ≤ r ∧ r' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' I} :=
    ⟨1, by rintro _ ⟨j', -, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltIdealNorm_le_one Vp χ j' I⟩
  apply le_antisymm
  · refine Real.sSup_le (fun x hx => ?_) (NNReal.coe_nonneg _)
    obtain ⟨j', hj', hsc, hd, rfl⟩ := hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.chartIdealUntiltNorm_eq_sup Vp χ j' hj'.2 I H hH]
    refine NNReal.coe_le_coe.2 (Finset.sup_mono_fun fun h _ => ?_)
    obtain ⟨⟨τ₀', hL'⟩, hD'⟩ := hj'
    exact le_csSup (hbdd h) ⟨j', τ₀', hL', hD', hsc, by exact_mod_cast hd, rfl⟩
  · have h0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ j I := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_nonneg Vp χ γ j I
    rw [← Real.coe_toNNReal _ h0]
    refine NNReal.coe_le_coe.2 (Finset.sup_le fun h _ => ?_)
    obtain ⟨⟨τ₀, hL⟩, hD⟩ := hj
    refine csSup_le ⟨_, j, τ₀, hL, hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.sameCentre_refl Vp j, by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltDistance_self]; exact zero_le, rfl⟩ ?_
    rintro _ ⟨j', τ₀', hL', hD', hsc, hd, rfl⟩
    rw [Real.le_toNNReal_iff_coe_le h0]
    refine le_trans ?_ (le_csSup hbdd' ⟨j', ⟨⟨τ₀', hL'⟩, hD'⟩, hsc, by exact_mod_cast hd, rfl⟩)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.chartIdealUntiltNorm_eq_sup Vp χ j' hD' I H hH]
    exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' h)) ‹_›)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.FinsetSuprema
