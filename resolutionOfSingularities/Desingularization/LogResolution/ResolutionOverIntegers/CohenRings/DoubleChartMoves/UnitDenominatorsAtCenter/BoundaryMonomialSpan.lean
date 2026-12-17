import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerModIdeal
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {n : ℕ} {S : Type u} [CommRing S]

theorem boundaryMonomialAt_eq_map_prod (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ = τ (∏ i, C.coord i ^ C.α i) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt, map_prod, map_pow]

theorem p_mem_span_teichmuller_boundaryMonomialAt (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : S →+* O)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V C j τ) :
    (p : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ), j (C.definingEquation p)} :
      Set (WittVector p O)) := by
  have h1 := hC.2.2 (∏ i, C.coord i ^ C.α i)
  have e1 : τ (∏ i, C.coord i ^ C.α i) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ := (boundaryMonomialAt_eq_map_prod C τ).symm
  rw [e1] at h1
  have hT : WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) ∈
      Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) :=
    Ideal.subset_span (by simp)
  have hξ : j (C.definingEquation p) ∈
      Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) :=
    Ideal.subset_span (by simp)
  have hx : j (∏ i, C.coord i ^ C.α i) ∈
      Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) := by
    have e2 : j (∏ i, C.coord i ^ C.α i) = (j (∏ i, C.coord i ^ C.α i) -
        WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ)) + WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) := by
      ring
    rw [e2]; exact Ideal.add_mem _ h1 hT
  have e : (p : WittVector p O) = j (C.definingEquation p) + j (∏ i, C.coord i ^ C.α i) * j C.g := by
    simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast]; ring
  rw [e]
  exact Ideal.add_mem _ hξ (Ideal.mul_mem_right _ _ hx)

theorem constantCoeff_mem_span_boundaryMonomialAt (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : S →+* O)
    (hd : IsDistinguished V (j (C.definingEquation p)))
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V C j τ) {x : WittVector p O}
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O))) :
    WittVector.constantCoeff x ∈ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ} := by
  have hU := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  obtain ⟨a, w, -, -, hξ⟩ := hd
  have hp := p_mem_span_teichmuller_boundaryMonomialAt V C j τ hC
  have haI : WittVector.teichmuller p a ∈
      Ideal.span ({WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) := by
    have e : WittVector.teichmuller p a = j (C.definingEquation p) - (p : WittVector p O) * w := by rw [hξ]; ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ hp)
  have hle : V.v a ≤ V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) := by
    rw [← hU.1 a]; exact (hU.2.2.2.1 (WittVector.teichmuller p a) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ)).2 haI
  have hdvd := V.dvd_of_le a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) hle
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hx
  rw [← hcd, hξ]
  simp only [map_add, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, zero_mul, add_zero]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 hdvd))

theorem untiltNorm_coord_eq (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : S →+* O)
    (hd : IsDistinguished V (j (C.definingEquation p)))
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V C j τ) (i : Fin n) (hi : i ∈ C.xs) :
    untiltNorm V (j (C.definingEquation p)) (j (C.coord i)) = V.v (τ (C.coord i)) := by
  have hT1 := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).1
  have hne : τ (C.coord i) ≠ 0 := by
    intro h0
    apply hC.1.1
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega))
  have hpos : 0 < V.v (τ (C.coord i)) := pos_iff_ne_zero.2 (fun h => hne (V.eq_zero _ h))
  have hlt : untiltNorm V (j (C.definingEquation p)) (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) < V.v (τ (C.coord i)) := by
    refine lt_of_le_of_lt (hC.2.1 i hi) ?_
    calc V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) * V.v (τ (C.coord i)) < 1 * V.v (τ (C.coord i)) :=
          mul_lt_mul_of_pos_right hC.1.2 hpos
      _ = _ := one_mul _
  have e : j (C.coord i) = (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) +
      WittVector.teichmuller p (τ (C.coord i)) := by ring
  rw [e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_add_eq_of_lt V hd (by rw [hT1]; exact hlt), hT1]

theorem untiltNorm_prod_coord_pow_eq (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : S →+* O)
    (hd : IsDistinguished V (j (C.definingEquation p)))
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V C j τ) :
    untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) = V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) := by
  rw [map_prod, show untiltNorm V (j (C.definingEquation p)) (∏ i, j (C.coord i ^ C.α i)) =
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom V _ hd (∏ i, j (C.coord i ^ C.α i)) from rfl, map_prod]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
  rw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow j, map_pow (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom V _ hd), map_pow V.v]
  by_cases hi : i ∈ C.xs
  · congr 1; exact untiltNorm_coord_eq V C j τ hd hC i hi
  · rw [C.α_zero i hi, pow_zero, pow_zero]
end

section
variable {S : Type u} [CommRing S]

theorem sub_mem_span_of_congruences (τ : S →+* O) (FF xa : S) (hFF : FF ∈ Ideal.span ({(p : S), xa} : Set S)) (m : ℕ)
    (sx sg sa s'x s'h s'b : S) (h1 : sx * sg ^ m - sa ∈ Ideal.span {FF})
    (h2 : sa - s'b ∈ Ideal.span ({(p : S), xa} : Set S)) (h3 : sg - s'h ∈ Ideal.span ({(p : S), xa} : Set S))
    (h4 : s'x * s'h ^ m - s'b ∈ Ideal.span {(p : S)}) (hu : IsUnit (τ s'h)) :
    τ sx - τ s'x ∈ Ideal.span {τ xa} := by
  set f := (Ideal.Quotient.mk (Ideal.span {τ xa})).comp τ with hf
  have hI : Ideal.span ({(p : S), xa} : Set S) ≤ RingHom.ker f := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · show f (p : S) = 0
      rw [hf, RingHom.comp_apply, map_natCast, CharP.cast_eq_zero, map_zero]
    · show f xa = 0
      rw [hf, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
  have hz : ∀ y ∈ Ideal.span ({(p : S), xa} : Set S), f y = 0 := fun y hy => hI hy
  have hFFz : ∀ y ∈ Ideal.span {FF}, f y = 0 := fun y hy =>
    hz y ((Ideal.span_singleton_le_iff_mem _).2 hFF hy)
  have hpz : ∀ y ∈ Ideal.span {(p : S)}, f y = 0 := fun y hy =>
    hz y ((Ideal.span_mono (by simp)) hy)
  have e1 := hFFz _ h1
  have e2 := hz _ h2
  have e3 := hz _ h3
  have e4 := hpz _ h4
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at e1 e2 e3 e4
  have hu' : IsUnit (f s'h ^ m) := (hu.map (Ideal.Quotient.mk (Ideal.span {τ xa}))).pow m
  have key : f sx = f s'x := by
    apply hu'.mul_right_cancel
    rw [← e3, e1, e2, ← e4, e3]
  rw [← Ideal.Quotient.eq]
  exact key
end

theorem sub_mem_span_of_algebraMap_eq_cast (V : PerfectCompleteValuation p O) {ξ₁ ξ₂ : WittVector p O} (h : ξ₁ = ξ₂) (u w : WittVector p O)
    (e : algebraMap (UntiltRing V ξ₁) (UntiltField V ξ₁) (Ideal.Quotient.mk _ u) =
      cast (congrArg (UntiltField V) h.symm) (algebraMap (UntiltRing V ξ₂) (UntiltField V ξ₂) (Ideal.Quotient.mk _ w))) :
    u - w ∈ Ideal.span {ξ₂} := by
  subst h
  have e' : algebraMap (UntiltRing V ξ₁) (UntiltField V ξ₁) (Ideal.Quotient.mk _ u) =
      algebraMap (UntiltRing V ξ₁) (UntiltField V ξ₁) (Ideal.Quotient.mk _ w) := e
  have := IsFractionRing.injective (UntiltRing V ξ₁) (UntiltField V ξ₁) e'
  exact Ideal.Quotient.eq.1 this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.BoundaryMonomialReading
