import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O)

theorem untiltNorm_add_eq_of_lt {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O)
    (h : untiltNorm V ξ y < untiltNorm V ξ x) :
    untiltNorm V ξ (x + y) = untiltNorm V ξ x := by
  obtain ⟨-, hMul, hAdd, -, -, -, -, -, -, hU, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have hneg : untiltNorm V ξ (-y) = untiltNorm V ξ y := by
    rw [neg_eq_neg_one_mul, hMul, hU _ isUnit_one.neg, one_mul]
  apply le_antisymm
  · exact (hAdd x y).trans (max_le le_rfl h.le)
  · have h2 := hAdd (x + y) (-y)
    rw [add_neg_cancel_right, hneg] at h2
    rcases le_max_iff.1 h2 with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem exists_eq_teichmuller_constantCoeff_add_mul (x : WittVector p O) : ∃ y : WittVector p O,
    x = WittVector.teichmuller p (WittVector.constantCoeff x) + (p : WittVector p O) * y := by
  obtain ⟨y, hy⟩ := PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero (x - WittVector.teichmuller p (WittVector.constantCoeff x))
    (by rw [map_sub, PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self])
  exact ⟨y, by rw [← hy]; ring⟩

theorem constantCoeff_mem_span_of_mem_span_pair {ξ : WittVector p O} {c : O}
    (hξc : WittVector.constantCoeff ξ ∈ Ideal.span {c}) {x : WittVector p O}
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    WittVector.constantCoeff x ∈ Ideal.span {c} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  rw [map_add, map_mul, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self c))
    (Ideal.mul_mem_left _ _ hξc)

theorem mem_span_pair_of_constantCoeff_mem_span {ξ : WittVector p O} {c : O}
    (hp : (p : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)))
    {x : WittVector p O}
    (hx : WittVector.constantCoeff x ∈ Ideal.span {c}) :
    x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
  obtain ⟨y, hy⟩ := exists_eq_teichmuller_constantCoeff_add_mul x
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hx
  rw [hy, ← hd, map_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ hp)

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions
