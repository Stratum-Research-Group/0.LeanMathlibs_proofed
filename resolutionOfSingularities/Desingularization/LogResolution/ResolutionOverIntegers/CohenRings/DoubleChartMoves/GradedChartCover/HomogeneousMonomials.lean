import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.HomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedRingAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts

universe u

theorem prod_pow_mem_piece {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j n : ℕ} (G : TorusGrading k K j) (xs : Finset (Fin n))
    (x : Fin n → K) (d : Fin n → Fin j → ℤ) (hx : ∀ i ∈ xs, x i ∈ G.pc (d i)) (a : Fin n → ℕ) (ha : ∀ i ∉ xs, a i = 0) :
    (∏ i, x i ^ a i) ∈ G.pc (∑ i, a i • d i) := by
  classical
  have key : ∀ s : Finset (Fin n), (∏ i ∈ s, x i ^ a i) ∈ G.pc (∑ i ∈ s, a i • d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using G.one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine G.mul _ _ _ _ ?_ ih
      by_cases h : i ∈ xs
      · exact pow_mem_piece G (hx i h) _
      · rw [ha i h]; simpa using G.one
  exact key _

theorem prod_coord_pow_mul_mem_homogeneous {p n j : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C j) (a : Fin n → ℕ) {w : S} {d : Fin j → ℤ} (hw : w ∈ 𝒢.𝒜 d) :
    (∏ i, C.coord i ^ a i) * w ∈ 𝒢.𝒜 (∑ i, a i • 𝒢.wt i + d) := by
  classical
  let 𝒢₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedModPowers S C.completionIdeal j := ⟨𝒢.𝒜, 𝒢.graded, 𝒢.closed⟩
  have key : ∀ s : Finset (Fin n), (∏ i ∈ s, C.coord i ^ a i) ∈ 𝒢.𝒜 (∑ i ∈ s, a i • 𝒢.wt i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.GradingModPowers.one_mem_homogeneous_zero 𝒢₀
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.GradingModPowers.mul_mem_homogeneous 𝒢₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAwayLocalization.pow_mem_homogeneous 𝒢₀ (𝒢.ht i) _) ih
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.GradingModPowers.mul_mem_homogeneous 𝒢₀ (key _) hw

theorem isUnit_of_natCast_mul_one_sub_eq_monomial_mul {p n : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {v y : S}
    (h : (p : S) * (1 - v) = C.monomial * y) : IsUnit v := by
  by_contra hv
  obtain ⟨m, hm, hvm⟩ := exists_max_ideal_of_mem_nonunits hv
  have hcm : C.completionIdeal ≤ m := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.completionIdeal_le_jacobson_bot C).trans
    (sInf_le (⟨bot_le, hm⟩ : (⊥ : Ideal S) ≤ m ∧ m.IsMaximal) : (⊥ : Ideal S).jacobson ≤ m)
  have hx : C.monomial ∈ m := hcm (Ideal.subset_span (by simp))
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hm.isPrime)).1 hx
  have hα : C.α i ≠ 0 := fun h0 => hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa [h0] using hi))
  have h1 : 1 - v ∈ Ideal.span {C.coord i} := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.mem_span_coord_of_natCast_mul_mem C i (by
    rw [h, Ideal.mem_span_singleton]
    exact ((dvd_pow_self _ hα).trans (Finset.dvd_prod_of_mem (fun i => C.coord i ^ C.α i) (Finset.mem_univ i))).mul_right _)
  have h2 : 1 - v ∈ m := (Ideal.span_singleton_le_iff_mem _).2 (hm.isPrime.mem_of_pow_mem _ hi) h1
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.add_mem h2 hvm))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift
