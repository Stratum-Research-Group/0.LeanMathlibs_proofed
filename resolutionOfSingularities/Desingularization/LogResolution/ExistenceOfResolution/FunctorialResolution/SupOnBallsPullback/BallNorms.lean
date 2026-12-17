import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallSurjectivityCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallNorms
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  refine csInf_le (OrderBot.bddBelow _) ⟨1, ?_, map_one Vp.v⟩
  show x ∈ Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O))
  have h : WittVector.teichmuller p (1 : O) ∈
      Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O)) :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [Ideal.eq_top_of_isUnit_mem _ h (by rw [map_one]; exact isUnit_one)]
  exact Submodule.mem_top

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltNorm_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ 0 = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨0, ?_, map_zero _⟩) bot_le
  show (0 : WittVector p O) ∈ Ideal.span _
  exact Submodule.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltDistance_self (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C j j = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltNorm_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.sameCentre_refl (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (j : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j := fun s => by simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltIdealNorm_nonneg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  refine Real.sSup_nonneg fun r hr => ?_
  obtain ⟨_, _, rfl⟩ := hr
  exact NNReal.coe_nonneg _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltIdealNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  refine Real.sSup_le (fun r hr => ?_) zero_le_one
  obtain ⟨_, _, rfl⟩ := hr
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltNorm_le_one Vp _ _

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O)
    (K : V.IdealSheafData) : Set ℝ :=
  {r : ℝ | ∃ j' : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) ∧
        r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.bddAbove_ballNorms (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O)
    (K : V.IdealSheafData) : BddAbove (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ γ j K) := by
  refine ⟨1, fun r hr => ?_⟩
  obtain ⟨_, _, _, _, rfl⟩ := hr
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltIdealNorm_le_one Vp _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.mem_ballNorms_self (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (K : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j K ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ γ j K :=
  ⟨j, hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.sameCentre_refl Vp j, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltDistance_self, NNReal.coe_zero]; exact NNReal.coe_nonneg _, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.sSup_ballNorms_nonneg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (γ : Fin χ.n → ℕ)
    (j : χ.S →+* WittVector p O) (K : V.IdealSheafData) : 0 ≤ sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ballNorms Vp χ γ j K) := by
  refine Real.sSup_nonneg fun r hr => ?_
  obtain ⟨_, _, _, _, rfl⟩ := hr
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltIdealNorm_nonneg Vp _ _ _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallNorms
