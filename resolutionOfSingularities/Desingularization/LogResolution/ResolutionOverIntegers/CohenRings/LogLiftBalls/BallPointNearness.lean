import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

theorem ballPointIsNear {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : BallPointIsNear V n S := by
  intro Ch j J ε ψ hJ hψ
  obtain ⟨ϖ, hϖ, hdiv⟩ : ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ i, ϖ ∣ ε i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨0, by rw [map_zero]; exact zero_lt_one, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => V.v (ε i)) Finset.univ_nonempty
      exact ⟨ε i0, hψ.1 i0, fun i => V.dvd_of_le _ _ (hi0 i (Finset.mem_univ i))⟩
  choose c hc using hdiv
  refine ⟨ϖ, hϖ, fun s => ?_⟩
  have h0 : constantCoeff (J s - C (j s)) = 0 := by
    rw [map_sub, hJ.1 s, constantCoeff_C, sub_self]
  obtain ⟨G, hG⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.exists_eq_sum_X_mul_of_constantCoeff_eq_zero _ h0
  have hd : ψ (J s) - j s =
      WittVector.teichmuller p ϖ * ∑ i, WittVector.teichmuller p (c i) * ψ (G i) := by
    have h2 := congrArg ψ hG
    rw [map_sub, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, map_sum] at h2
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hψ.2 i, hc i, map_mul]; ring
  show Ideal.Quotient.mk _ (ψ (J s)) - Ideal.Quotient.mk _ (j s) ∈ _
  rw [← map_sub, hd, map_mul]
  exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
