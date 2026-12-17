import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u w
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem sub_mem_span_of_untiltNorm_lt_one (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n : ℕ} {S : Type w} [CommRing S]
    (C : StrictLogChart p n S) (f g : S →+* WittVector p O) (ht : ∀ i, f (C.coord i) - g (C.coord i) ∈ Ideal.span {ξ})
    (r : ℝ≥0) (hr : r < 1) (hs : ∀ s, untiltNorm V ξ (f s - g s) ≤ r) : ∀ s, f s - g s ∈ Ideal.span {ξ} := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨-, -, -, hnle, -⟩ := hN _ hξ
  have hξ' := hξ
  obtain ⟨a, w, ha, hw, he⟩ := hξ'
  obtain ⟨c, hc, hle⟩ := UntiltNormEstimates.exists_lt_one_le_valuation V (max r (V.v a)) (max_lt hr ha)
  exact UntiltNormEstimates.sub_mem_span_of_coord_sub_mem_span V hN hξ C f g ht c hc (UntiltNormEstimates.natCast_mem_span_teichmuller_of_le V a w hw he c ((le_max_right _ _).trans hle))
    fun s => (hnle _ _).1 ((hs s).trans ((le_max_left _ _).trans hle))

theorem exists_untiltNorm_sub_lt_one_of_isNear {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type w} [CommRing S] {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hξ : IsDistinguished V (j' (C.definingEquation p))) (h : IsNear V C j j') :
    ∃ r : ℝ≥0, r < 1 ∧ ∀ s, untiltNorm V (j' (C.definingEquation p)) (j' s - j s) ≤ r := by
  obtain ⟨ϖ, hϖ, hs⟩ := UntiltNormEstimates.exists_sub_mem_span_of_isNear h
  obtain ⟨-, -, -, hnle, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  exact ⟨_, hϖ, fun s => (hnle _ _).2 (hs s)⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
