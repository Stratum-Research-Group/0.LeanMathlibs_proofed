import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isNilpotent_of_valuation_lt (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.IsNilpotentMkOfValuationLtOne Vp := by
  intro ϖ y hϖ hy
  have hpos : 0 < Vp.v ϖ := by
    rw [pos_iff_ne_zero]
    exact fun h => hϖ (Vp.eq_zero _ h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hy
  refine ⟨n, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  apply Vp.dvd_of_le
  rw [map_pow]
  exact hn.le

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
