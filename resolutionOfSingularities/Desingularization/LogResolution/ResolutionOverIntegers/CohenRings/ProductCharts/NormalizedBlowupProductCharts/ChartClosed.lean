import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormBoundHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u
namespace ClosedBallNormBound
namespace ValuationCongruence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem congr_of_sub_mem_span_singleton (V : PerfectCompleteValuation p O) {ξ x y : WittVector p O} (h : x - y ∈ Ideal.span {ξ}) :
    untiltNorm V ξ x = untiltNorm V ξ y := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  have hsub : Ideal.span {ξ} ≤ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
    Ideal.span_mono (by simp)
  have hxy := hsub h
  constructor
  · intro hx
    have hm := Ideal.sub_mem _ hx hxy
    simpa using hm
  · intro hy
    have hm := Ideal.add_mem _ hy hxy
    simpa using hm

theorem exists_valuation_eq_of_pos (V : PerfectCompleteValuation p O) {n : ℕ} (ε : Fin n → O) (h : 0 < ballRadius V ε) :
    ∃ i, V.v (ε i) = ballRadius V ε := by
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i => V.v (ε i))
    refine ⟨i, ?_⟩
    unfold ballRadius
    exact hi.symm
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    unfold ballRadius at h
    rw [hne, Finset.sup_empty] at h
    exact lt_irrefl _ h

end ValuationCongruence

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ClosedBallNormBound.ValuationCongruence in
theorem chartClosed {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) : NormBoundOfOpenBallBound V := by
  intro hAC n S _ C j j' τ τ' J s r B hj hj' hJ hSC hd hr0 hr1 hB
  have hd1 : chartDistance V C j j' < 1 := lt_of_le_of_lt hd hr1
  obtain ⟨ε, ψ, hball, hspan, hcong⟩ :=
    ChartDistanceBallPoints.ballPointSurjective V n S hAC C j j' τ τ' J hj hj' hJ hSC hd1
  have hnorm : untiltNorm V (j' (C.definingEquation p)) (j' s) = untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J s)) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V hspan.symm]
    exact congr_of_sub_mem_span_singleton V (hspan ▸ hcong s)
  obtain ⟨hlift2, hdist2⟩ := ChartDistanceBallPoints.ballPointIsLiftWithDistEqRadius V n S C j τ J ε ψ hj hJ hball
  have hcong' : ∀ s, (ψ.toRingHom.comp J) s - j' s ∈ Ideal.span {j' (C.definingEquation p)} := by
    intro s
    have hm := Submodule.neg_mem _ (hcong s)
    simpa [neg_sub] using hm
  have hind := ChartDistanceBallPoints.distIndependentOfLift V n S hAC C j j j' (ψ.toRingHom.comp J) τ τ τ' τ
    hj hj hj' hlift2 (fun s => by simp) hcong' hSC hd1
  have hrad : ballRadius V ε = chartDistance V C j j' := by rw [← hdist2, hind]
  rw [hnorm]
  rcases lt_or_eq_of_le (hrad ▸ hd : ballRadius V ε ≤ r) with hlt | heq
  · exact hB ε ψ hball hlt
  obtain ⟨i, hi⟩ := exists_valuation_eq_of_pos V ε (heq ▸ hr0)
  rw [heq] at hi
  have hρ0 : ε i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hi
    exact (ne_of_lt hr0) hi
  have hρ1 : V.v (ε i) < 1 := hball.1 i
  obtain ⟨h, hh⟩ := ChartDistanceBallPoints.formalExpansionEquationIsDistinguishedSeries V n S C j τ J hj hJ
  obtain ⟨hcl, hop⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.supEqGaussNorm V n (∏ k, τ k ^ C.α k) (ε i) h (J s) hj.2.2 hρ0 hρ1
  have h1 : untiltNorm V (ψ (J (C.definingEquation p))) (ψ (J s)) ≤
      gaussNorm V (rescaleByTeichmuller (ε i) (distinguishedPowerSeries (∏ k, τ k ^ C.α k) h)) (rescaleByTeichmuller (ε i) (J s)) := by
    rw [hh]
    exact hcl.1 ⟨(ε, ψ), ⟨hball, by rw [hi, heq]⟩, rfl⟩
  have h2 : gaussNorm V (rescaleByTeichmuller (ε i) (distinguishedPowerSeries (∏ k, τ k ^ C.α k) h)) (rescaleByTeichmuller (ε i) (J s)) ≤ B := by
    apply hop.2
    rintro x ⟨⟨ε', ψ'⟩, ⟨hb', hlt'⟩, rfl⟩
    have hB' := hB ε' ψ' hb' (by rw [hi] at hlt'; exact hlt')
    rw [hh] at hB'
    exact hB'
  exact le_trans h1 h2

end ClosedBallNormBound

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
