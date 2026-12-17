import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.NewtonPolygonRoots
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerApproxRoot
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.TeichmullerSums
section

open Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_add_sub_mem_span_p (a b : O) :
    WittVector.teichmuller p a + WittVector.teichmuller p b - WittVector.teichmuller p (a + b) ∈
      Ideal.span {(p : WittVector p O)} := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.sub_teichmuller_coeff_zero_mem_span_p (p := p) (O := O)
    (WittVector.teichmuller p a + WittVector.teichmuller p b - WittVector.teichmuller p (a + b))
  have h0 : (WittVector.teichmuller p a + WittVector.teichmuller p b -
      WittVector.teichmuller p (a + b)).coeff 0 = 0 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_add, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_zero, sub_self]
  rwa [h0, WittVector.teichmuller_zero, sub_zero] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_add_sub_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {a b γ : O} (ha : V.v a ≤ V.v γ) (hb : V.v b ≤ V.v γ) :
    WittVector.teichmuller p a + WittVector.teichmuller p b - WittVector.teichmuller p (a + b) ∈
      Ideal.span {(p : WittVector p O) * WittVector.teichmuller p γ} := by
  obtain ⟨a', rfl⟩ := V.dvd_of_le a γ ha
  obtain ⟨b', rfl⟩ := V.dvd_of_le b γ hb
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_add_sub_mem_span_p (p := p) a' b')
  rw [← mul_add, map_mul, map_mul, map_mul]
  refine Ideal.mem_span_singleton'.2 ⟨m, ?_⟩
  linear_combination (WittVector.teichmuller p γ) * hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_sum_sub_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (γ : O) (α : ℕ → O) :
    ∀ N, (∀ n ∈ range N, V.v (α n) ≤ V.v γ) →
    ∑ n ∈ range N, WittVector.teichmuller p (α n) -
      WittVector.teichmuller p (∑ n ∈ range N, α n) ∈
        Ideal.span {(p : WittVector p O) * WittVector.teichmuller p γ} := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro h
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 := ih (fun n hn => h n (Finset.mem_range.2 (by have := Finset.mem_range.1 hn; omega)))
    have hs : V.v (∑ n ∈ range N, α n) ≤ V.v γ :=
      V.v.map_sum_le fun n hn => h n (Finset.mem_range.2 (by have := Finset.mem_range.1 hn; omega))
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_add_sub_mem V hs (h N (Finset.mem_range.2 (by omega)))
    have e : ∑ n ∈ range N, WittVector.teichmuller p (α n) + WittVector.teichmuller p (α N) -
        WittVector.teichmuller p (∑ n ∈ range N, α n + α N) =
        (∑ n ∈ range N, WittVector.teichmuller p (α n) -
            WittVector.teichmuller p (∑ n ∈ range N, α n)) +
          (WittVector.teichmuller p (∑ n ∈ range N, α n) + WittVector.teichmuller p (α N) -
            WittVector.teichmuller p (∑ n ∈ range N, α n + α N)) := by ring
    rw [e]
    exact add_mem h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_mem_jacobson (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {c : O} (hc : V.v c < 1) :
    WittVector.teichmuller p c ∈ (⊥ : Ideal (WittVector p O)).jacobson := by
  by_cases h0 : c = 0
  · rw [h0, WittVector.teichmuller_zero]; exact Ideal.zero_mem _
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V c h0 hc
  exact IsAdicComplete.le_jacobson_bot (I := Ideal.span {WittVector.teichmuller p c})
    (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.isUnit_add_jacobson {w j : WittVector p O} (hw : IsUnit w)
    (hj : j ∈ (⊥ : Ideal (WittVector p O)).jacobson) :
    IsUnit (w + j) := by
  obtain ⟨u, rfl⟩ := hw
  have h := (Ideal.mem_jacobson_bot.1 hj) (↑u⁻¹)
  have e : (↑u : WittVector p O) + j = (j * ↑u⁻¹ + 1) * ↑u := by
    rw [add_mul, mul_assoc, Units.inv_mul, mul_one, one_mul, add_comm]
  rw [e]
  exact h.mul u.isUnit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.isDistinguished_add (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ z : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {c : O}
    (hc : V.v c < 1)
    (hz : z ∈ Ideal.span {WittVector.teichmuller p c}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ξ + z) := by
  obtain ⟨a, w, ha, hw, rfl⟩ := hξ
  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  obtain ⟨m', hm'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation.exists_sub_teichmuller_coeff_zero_eq_mul m
  set m0 := m.coeff 0
  have hcm : V.v (c * m0) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (V.le_one _)) hc
  obtain ⟨γ, hγ1, hγ2, hγ⟩ : ∃ γ : O, V.v a ≤ V.v γ ∧ V.v (c * m0) ≤ V.v γ ∧ V.v γ < 1 := by
    by_cases h : V.v a ≤ V.v (c * m0)
    · exact ⟨c * m0, h, le_rfl, hcm⟩
    · exact ⟨a, le_rfl, (not_le.1 h).le, ha⟩
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_add_sub_mem V hγ1 hγ2)
  rw [map_mul] at hs
  refine ⟨a + c * m0, w + (WittVector.teichmuller p c * m' + s * WittVector.teichmuller p γ),
    ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (V.v.map_add _ _) (max_lt ha hcm)
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.isUnit_add_jacobson hw (add_mem ?_ ?_)
    · exact Ideal.mul_mem_right _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_mem_jacobson V hc)
    · exact Ideal.mul_mem_left _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.teichmuller_mem_jacobson V hγ)
  · linear_combination (WittVector.teichmuller p c) * hm' - hs

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.TeichmullerSums
