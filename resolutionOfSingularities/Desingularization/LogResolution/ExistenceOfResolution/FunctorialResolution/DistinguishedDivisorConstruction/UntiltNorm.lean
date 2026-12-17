import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.TeichmullerSums
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UntiltNorm
section

open Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_teichmuller (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (c : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c) = V.v c :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1 c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_add_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ 1 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.1 x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_congr (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x y : WittVector p O}
    (h : x - y ∈ Ideal.span {ξ}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.1 x y h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_unit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x : WittVector p O}
    (h : IsUnit x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = 1 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 x h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_eq_zero_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x : WittVector p O} :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = 0 ↔ x ∈ Ideal.span {ξ} :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.1 x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_of_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {z y : WittVector p O}
    (h : z ∈ Ideal.span {y}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ z ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hξ]
  exact mul_le_of_le_one_left zero_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_one V hξ k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_teichmuller (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {z : WittVector p O} {c : O}
    (h : z ∈ Ideal.span {WittVector.teichmuller p c}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ z ≤ V.v c :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_of_mem_span V hξ h).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_teichmuller V hξ c).le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_neg_teichmuller (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (c : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (-WittVector.teichmuller p c) = V.v c := by
  rw [neg_eq_neg_one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_unit V hξ isUnit_one.neg, one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_teichmuller V hξ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_expansion (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (x : WittVector p O) :
    ∀ N : ℕ, ∃ (e : ℕ → O) (R : WittVector p O),
      x = ∑ n ∈ range N, WittVector.teichmuller p (e n) * ξ ^ n + ξ ^ N * R := by
  intro N
  induction N with
  | zero => exact ⟨fun _ => 0, x, by simp⟩
  | succ N ih =>
    obtain ⟨e, R, hx⟩ := ih
    obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC ξ hξ R
    obtain ⟨R', hR'⟩ := Ideal.mem_span_singleton'.1 hc
    refine ⟨fun n => if n = N then c else e n, R', ?_⟩
    have h1 : ∀ n ∈ range N,
        WittVector.teichmuller p ((fun n => if n = N then c else e n) n) * ξ ^ n =
          WittVector.teichmuller p (e n) * ξ ^ n := fun n hn => by
      simp only [if_neg (Finset.mem_range.1 hn).ne]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, hx]
    dsimp only
    rw [if_pos rfl]
    linear_combination (-(ξ ^ N)) * hR'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UntiltNorm
