import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.NewtonPolygonRoots
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.TeichmullerSums
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UnitCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.UntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.ApproximationStep
section

open Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.approximation_step (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {x w : WittVector p O} {ϖ : O} {d : ℕ}
    (hd : 0 < d)
    (hϖ : V.v ϖ < 1) (hw : IsUnit w)
    (hx : x - (p : WittVector p O) ^ d * w ∈ Ideal.span {WittVector.teichmuller p ϖ})
    (Λ ε₀ : NNReal) (hε₀ : ε₀ ≤ Λ ^ d) (hΛ1 : Λ < 1) (ξ : WittVector p O) :
    ∃ t : O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) ≤ Λ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ ε₀ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ξ - WittVector.teichmuller p t) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ξ - WittVector.teichmuller p t) (p : WittVector p O) ≤ Λ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ξ - WittVector.teichmuller p t) x ≤ Λ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ∧
      V.v t ^ d ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  by_cases hyp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) ≤ Λ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ ε₀
  swap
  · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hyp⟩
  obtain ⟨hξ, hpΛ, hxε⟩ := hyp
  obtain ⟨e, R, hxe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_expansion V hAC hξ x (d + 1)
  have h0 : x - WittVector.teichmuller p (e 0) ∈ Ideal.span {ξ} := by
    rw [Ideal.mem_span_singleton']
    refine ⟨∑ n ∈ range d, WittVector.teichmuller p (e (n + 1)) * ξ ^ n + ξ ^ d * R, ?_⟩
    have hs : ∑ n ∈ range d, WittVector.teichmuller p (e (n + 1)) * ξ ^ (n + 1) =
        (∑ n ∈ range d, WittVector.teichmuller p (e (n + 1)) * ξ ^ n) * ξ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [hxe, Finset.sum_range_succ', hs]
    ring
  have hε : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = V.v (e 0) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_congr V hξ h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_teichmuller V hξ]
  obtain ⟨m, hmd, hem⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_unit_coeff V hd hξ hϖ hw hx e R hxe
  have hε₀1 : ε₀ < 1 := lt_of_le_of_lt hε₀ (pow_lt_one₀ zero_le hΛ1 (by omega))
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [← hε] at hem; rw [hem] at hxε; exact absurd hxε (not_le.2 hε₀1)
    · exact h
  obtain ⟨t, hroot, hbd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_root_newton_polygon V hAC d e m hm1 hmd hem
  have htm : V.v t ^ m ≤ V.v (e 0) := by
    have := hbd m (Finset.mem_range.2 (by omega)); rwa [hem, one_mul] at this
  have htd : V.v t ^ d ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
    rw [hε]; exact (pow_le_pow_of_le_one zero_le (V.le_one t) hmd).trans htm
  have htΛ : V.v t ≤ Λ :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by omega : d ≠ 0)).1 (htd.trans (hxε.trans hε₀))
  have ht1 : V.v t < 1 := lt_of_le_of_lt htΛ hΛ1
  have hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ξ - WittVector.teichmuller p t) := by
    rw [sub_eq_add_neg]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.isDistinguished_add V hξ ht1 (neg_mem (Ideal.mem_span_singleton_self _))
  have hξξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (ξ - WittVector.teichmuller p t) = V.v t := by
    have hm : ξ - WittVector.teichmuller p t - -WittVector.teichmuller p t
        ∈ Ideal.span {ξ} := by
      rw [sub_neg_eq_add, sub_add_cancel]; exact Ideal.mem_span_singleton_self _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_congr V hξ hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_neg_teichmuller V hξ]
  have hp' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ξ - WittVector.teichmuller p t) (p : WittVector p O) ≤ Λ := by
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V (ξ - WittVector.teichmuller p t) ξ hξ' hξ).2 (p : WittVector p O)
    rw [hξξ'] at this
    exact this.trans (max_le hpΛ htΛ)
  refine ⟨t, fun _ _ _ => ⟨hξ', hp', ?_, htd⟩⟩
  set y : WittVector p O := ∑ n ∈ range (d + 1), WittVector.teichmuller p (e n * t ^ n) +
    WittVector.teichmuller p (t ^ (d + 1)) * R with hy
  have hxy : x - y ∈ Ideal.span {ξ - WittVector.teichmuller p t} := by
    rw [← Ideal.Quotient.eq]
    have hq : Ideal.Quotient.mk (Ideal.span {ξ - WittVector.teichmuller p t}) ξ =
        Ideal.Quotient.mk (Ideal.span {ξ - WittVector.teichmuller p t})
          (WittVector.teichmuller p t) :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
    rw [hxe, hy]
    simp only [map_add, map_sum, map_mul, map_pow, hq]
  have hsum : ∑ n ∈ range (d + 1), WittVector.teichmuller p (e n * t ^ n) ∈
      Ideal.span {(p : WittVector p O) * WittVector.teichmuller p (e 0)} := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_sum_sub_mem V (e 0) (fun n => e n * t ^ n) (d + 1) (fun n hn => by
      rw [map_mul, map_pow]; exact hbd n hn)
    rwa [hroot, WittVector.teichmuller_zero, sub_zero] at h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_congr V hξ' hxy, hy]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_add_le V hξ' _ _).trans (max_le ?_ ?_)
  · refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_of_mem_span V hξ' hsum).trans ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hξ', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_teichmuller V hξ', ← hε]
    exact mul_le_mul' hp' le_rfl
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_mul V hξ', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_teichmuller V hξ', map_pow, pow_succ]
    calc V.v t ^ d * V.v t * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ξ - WittVector.teichmuller p t) R
          ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x * Λ * 1 :=
          mul_le_mul' (mul_le_mul' htd htΛ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.untiltNorm_le_one V hξ' R)
      _ = Λ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.ApproximationStep
