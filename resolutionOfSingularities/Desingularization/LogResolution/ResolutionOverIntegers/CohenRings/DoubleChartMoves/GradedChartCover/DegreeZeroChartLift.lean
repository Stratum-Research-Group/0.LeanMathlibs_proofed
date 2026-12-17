import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.HomogeneousMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartToQuotientPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartOfAssociatedMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts

universe u

theorem exists_chartHom_degree_zero_lift {p n nB j : ℕ} [Fact p.Prime] {S SB A AB : Type u} [CommRing S] [CommRing SB] [CommRing A] [CommRing AB]
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C j) {X : A}
    (E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C A (Ideal.span {X})) (hX : E.ι X = Ideal.Quotient.mk _ C.monomial) {xB : Fin nB → AB}
    (EB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine CB AB (Ideal.span {∏ i, xB i ^ CB.α i})) (hxB : ∀ i, EB.ι (xB i) = Ideal.Quotient.mk _ (CB.coord i))
    (jA : AB →+* A) (hj : X ∣ jA (∏ i, xB i ^ CB.α i))
    (h0 : ∀ a, ∃ y ∈ 𝒢.𝒜 0, Ideal.Quotient.mk _ y = E.ι (jA a))
    (m : Fin nB → S) (hm0 : ∀ i, m i ∈ 𝒢.𝒜 0) (hm : ∀ i, Ideal.Quotient.mk _ (m i) = E.ι (jA (xB i))) :
    ∃ Φ : SB →+* S, (∀ i, Φ (CB.coord i) = m i) ∧ (∀ s, Φ s ∈ 𝒢.𝒜 0) ∧ Φ (CB.definingEquation p) ∈ Ideal.span {C.definingEquation p} ∧
      ∀ a s, Ideal.Quotient.mk _ s = EB.ι a → Ideal.Quotient.mk _ (Φ s) = E.ι (jA a) := by
  have := C.noeth
  obtain ⟨φ0, hφ0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.exists_quotient_ringHom_compatible CB C EB E jA (by
    rw [Ideal.map_span, Set.image_singleton]; exact Ideal.span_singleton_le_span_singleton.2 hj)
  have hT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.formalEtaleTarget_completionIdeal_definingEquation C
  obtain ⟨Φ, hΦ, hΦt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.formalEtaleLiftExists p SB nB CB.coord CB.fpair S _ _ hT φ0 m
    (fun i => by rw [hm, hφ0 _ _ (hxB i).symm])
  have hl : ∀ a s, Ideal.Quotient.mk _ s = EB.ι a → Ideal.Quotient.mk _ (Φ s) = E.ι (jA a) := fun a s hs =>
    (RingHom.congr_fun hΦ s).trans (hφ0 a s hs)
  have hFF : Φ (CB.definingEquation p) ∈ Ideal.span {C.definingEquation p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hl 0 _ (by
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _), map_zero, map_zero]
  refine ⟨Φ, hΦt, fun s => ?_, hFF, hl⟩
  let gen : Fin 2 → S := ![C.definingEquation p, C.monomial]
  have hF : C.definingEquation p ∈ Ideal.span (Set.range gen) := Ideal.subset_span ⟨0, rfl⟩
  have hx : C.monomial ∈ Ideal.span (Set.range gen) := Ideal.subset_span ⟨1, rfl⟩
  have hFs : Ideal.span {C.definingEquation p} ≤ Ideal.span (Set.range gen) := (Ideal.span_singleton_le_iff_mem _).2 hF
  have hxB' : Φ CB.monomial ∈ Ideal.span (Set.range gen) := by
    obtain ⟨w, hw⟩ := hj
    obtain ⟨sw, hsw⟩ := Ideal.Quotient.mk_surjective (E.ι w)
    have e := hl (∏ i, xB i ^ CB.α i) CB.monomial (by
      rw [StrictLogChart.monomial, map_prod, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, hxB])
    rw [hw, map_mul, hX, ← hsw, ← map_mul, Ideal.Quotient.eq] at e
    simpa using Ideal.add_mem _ (hFs e) (Ideal.mul_mem_right sw _ hx)
  have hy : ∀ s, ∃ y ∈ 𝒢.𝒜 0, Φ s - y ∈ Ideal.span (Set.range gen) := fun s => by
    obtain ⟨a, sa, hsa, y, z, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.exists_eq_add_monomial_mul_add_definingEquation_mul EB s
    obtain ⟨y0, hy0, e0⟩ := h0 a
    refine ⟨y0, hy0, ?_⟩
    have e1 : Φ s - y0 = (Φ sa - y0) + Φ CB.monomial * Φ y + Φ (CB.definingEquation p) * Φ z := by
      rw [e, map_add, map_add, map_mul, map_mul]; ring
    rw [e1]
    exact Ideal.add_mem _ (Ideal.add_mem _ (hFs (Ideal.Quotient.eq.1 ((hl a sa hsa).trans e0.symm)))
      (Ideal.mul_mem_right _ _ hxB')) (Ideal.mul_mem_right _ _ (hFs hFF))
  choose y hy0 hy using hy
  obtain ⟨N, hN⟩ := hT.2.2.1
  let 𝒢₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedModPowers S C.completionIdeal j := ⟨𝒢.𝒜, 𝒢.graded, 𝒢.closed⟩
  have hxw : C.monomial ∈ 𝒢.𝒜 (∑ i, C.α i • 𝒢.wt i + 0) := by
    simpa [StrictLogChart.monomial] using prod_coord_pow_mul_mem_homogeneous 𝒢 C.α (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.GradingModPowers.one_mem_homogeneous_zero 𝒢₀)
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.GradingModPowers.mem_homogeneous_of_forall_mk_mem_pieceModPow 𝒢₀ fun M => ?_
  exact @Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.map_mem_homogeneous_zero_of_isPBasisPair p SB _ nB CB.coord CB.fpair j S _ _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.GradingModPowers.pieceModPow 𝒢₀ M) (𝒢₀.graded M)
    (Ideal.Quotient.mk (C.completionIdeal ^ M)) C.completionIdeal M N (fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx) hN 2 gen
    ![0, ∑ i, C.α i • 𝒢.wt i + 0] (fun i => by fin_cases i; exacts [⟨_, 𝒢.equation_mem_zero, rfl⟩, ⟨_, hxw, rfl⟩])
    (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.definingEquation_mem_completionIdeal C, Ideal.subset_span (by simp [gen])])) Φ y (fun s => ⟨_, hy0 s, rfl⟩)
    (fun i => ⟨_, hm0 i, by rw [hΦt]; rfl⟩) hy s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift
