import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltDistRadius
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace UntiltNormSpanBounds
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceCongr Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.VariableTruncation

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.untiltNorm_le_of_mem_span (V : PerfectCompleteValuation p O) {ξ x : WittVector p O} {c : O}
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    untiltNorm V ξ x ≤ V.v c := by
  unfold untiltNorm
  exact csInf_le (OrderBot.bddBelow _) ⟨c, hx, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.mem_span_teichmuller_one (ξ x : WittVector p O) :
    x ∈ Ideal.span ({WittVector.teichmuller p (1 : O), ξ} : Set (WittVector p O)) := by
  have h1 : (1 : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p (1 : O), ξ} : Set (WittVector p O)) :=
    Ideal.subset_span (by simp [map_one])
  rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]
  exact Submodule.mem_top

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.mul_mem_span_teichmuller_mul (ξ D y : WittVector p O) (c d : O)
    (hD : D ∈ Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)))
    (hy : y ∈ Ideal.span ({WittVector.teichmuller p c} : Set (WittVector p O))) :
    D * y ∈ Ideal.span ({WittVector.teichmuller p (d * c), ξ} : Set (WittVector p O)) := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [Ideal.mem_span_pair] at hD ⊢
  obtain ⟨a, b, hab⟩ := hD
  refine ⟨a * k, b * k * WittVector.teichmuller p c, ?_⟩
  rw [map_mul, ← hab]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.untiltNorm_mul_le_of_mem_span (V : PerfectCompleteValuation p O) (ξ D y : WittVector p O) (c : O)
    (hy : y ∈ Ideal.span ({WittVector.teichmuller p c} : Set (WittVector p O))) :
    untiltNorm V ξ (D * y) ≤ untiltNorm V ξ D * V.v c := by
  by_cases hc : V.v c = 0
  · have h0 : c = 0 := V.eq_zero c hc
    subst h0
    have hy0 : y = 0 := by
      rw [WittVector.teichmuller_zero, Ideal.mem_span_singleton, zero_dvd_iff] at hy
      exact hy
    subst hy0
    rw [mul_zero, hc, mul_zero]
    have : untiltNorm V ξ 0 ≤ V.v 0 := untiltNorm_le_of_mem_span V (Ideal.zero_mem _)
    simpa using this
  · have hpos : 0 < V.v c := pos_iff_ne_zero.mpr hc
    have key : ∀ d : O,
        D ∈ Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) →
        untiltNorm V ξ (D * y) / V.v c ≤ V.v d := by
      intro d hd
      rw [div_le_iff₀ hpos, ← map_mul]
      exact untiltNorm_le_of_mem_span V (mul_mem_span_teichmuller_mul ξ D y c d hd hy)
    have h2 : untiltNorm V ξ (D * y) / V.v c ≤ untiltNorm V ξ D := by
      show _ ≤ sInf ((fun c => V.v c) ''
        {c : O | D ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))})
      refine le_csInf ⟨V.v 1, 1, mem_span_teichmuller_one ξ D, rfl⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      exact key d hd
    exact (div_le_iff₀ hpos).mp h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.apply_mem_span_teichmuller_of_constantCoeff_eq_zero (V : PerfectCompleteValuation p O) {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O))
    (hf : MvPowerSeries.constantCoeff f = 0) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) (c : O)
    (hc : ∀ i, V.v (ε i) ≤ V.v c) :
    ψ f ∈ Ideal.span ({WittVector.teichmuller p c} : Set (WittVector p O)) := by
  have hd := sub_eq_sum_range_truncVarsBelow f ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceCongr.constantCoeffAlgHom n)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceCongr.constantCoeffAlgHom_apply, hf, sub_zero] at hd
  rw [hd]
  refine Ideal.sum_mem _ fun i hi => ?_
  have hi' : i < n := Finset.mem_range.mp hi
  obtain ⟨g, hg⟩ := X_dvd_truncVarsBelow_sub_succ f i hi'
  have e1 : ψ (truncVarsBelow f i) - ψ (truncVarsBelow f (i + 1)) =
      WittVector.teichmuller p (ε ⟨i, hi'⟩) * ψ g := by
    rw [← map_sub, hg, map_mul, hψ.2]
  have e0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceCongr.constantCoeffAlgHom n (truncVarsBelow f i) - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceCongr.constantCoeffAlgHom n (truncVarsBelow f (i + 1)) = 0 := by
    rw [← map_sub, hg, map_mul, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceCongr.constantCoeffAlgHom_isOpenUnitBallPoint V n).2]
    simp [WittVector.teichmuller_zero]
  have heq : (ψ (truncVarsBelow f i) - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceCongr.constantCoeffAlgHom n (truncVarsBelow f i)) -
      (ψ (truncVarsBelow f (i + 1)) - Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceCongr.constantCoeffAlgHom n (truncVarsBelow f (i + 1)))
      = WittVector.teichmuller p (ε ⟨i, hi'⟩) * ψ g := by
    linear_combination e1 - e0
  rw [heq]
  obtain ⟨k, hk⟩ := V.dvd_of_le (ε ⟨i, hi'⟩) c (hc _)
  rw [hk, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.exists_valuation_eq_ballRadius (V : PerfectCompleteValuation p O) {n : ℕ} (ε : Fin n → O) :
    ∃ c : O, V.v c = ballRadius V ε ∧ ∀ i, V.v (ε i) ≤ V.v c := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · refine ⟨0, ?_, fun i => (IsEmpty.false i).elim⟩
    simp [ballRadius, Finset.univ_eq_empty]
  · obtain ⟨m, -, hm⟩ :=
      Finset.exists_max_image Finset.univ (fun i => V.v (ε i)) Finset.univ_nonempty
    exact ⟨ε m, le_antisymm (Finset.le_sup (f := fun j => V.v (ε j)) (Finset.mem_univ m))
      (Finset.sup_le fun i _ => hm i (Finset.mem_univ i)), fun i => hm i (Finset.mem_univ i)⟩

end UntiltNormSpanBounds

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
