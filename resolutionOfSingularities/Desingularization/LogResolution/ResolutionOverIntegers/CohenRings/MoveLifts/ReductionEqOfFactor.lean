import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ThetaCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace MoveBallIsometry

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal MvPolynomial

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {r' : ℕ}

theorem comp_factor_eq_of_reductionEq (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O}
    {τ ξ : Fin n → O} {ξe : Fin r' → O}
    {ϖ : O} (hdiv : Ideal.span {admissibleMonomial C ξ} ≤ Ideal.span {ϖ})
    {ρ ρ' : TorsorCoordRing p C r' →+* O ⧸ Ideal.span {admissibleMonomial C ξ}}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hR : IsReduction C j ξ ξe (admissibleMonomial C ξ) ρ)
    (hR' : IsReduction C j' ξ ξe (admissibleMonomial C ξ) ρ')
    (hE : ReductionEq C j j' ϖ)
    (hU : ∀ i ∉ C.xs, Ideal.Quotient.factor hdiv (ρ (algebraMap _ _ (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))) =
      Ideal.Quotient.factor hdiv (ρ' (algebraMap _ _ (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))))) :
    (Ideal.Quotient.factor hdiv).comp ρ = (Ideal.Quotient.factor hdiv).comp ρ' := by
  apply torsorCoordRing_ringHom_ext C
  · intro s
    simp only [RingHom.comp_apply, ofChartRing]
    rw [hR.1 s, hR'.1 s, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq,
      ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (hE.1 s)
  · intro x
    rcases x with i | e
    · by_cases hi : i ∈ C.xs
      · obtain ⟨l, hl, hρ⟩ := hR.2.1 i hi
        obtain ⟨l', hl', hρ'⟩ := hR'.2.1 i hi
        simp only [RingHom.comp_apply]
        rw [hρ, hρ', Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (hE.2 i hi)
        haveI := PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
        have key : (l - l' - l' * z * ϖ) * WittVector.constantCoeff (j (C.coord i)) = 0 := by
          linear_combination hl - hl' - l' * hz
        have h2 := (mul_eq_zero.mp key).resolve_right (theta_coord_ne_zero V C hL hi)
        exact Ideal.mem_span_singleton'.2 ⟨l' * z, by linear_combination -h2⟩
      · exact hU i hi
    · simp only [RingHom.comp_apply]
      rw [hR.2.2 e, hR'.2.2 e]

theorem reductionEq_of_comp_factor_eq (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {j j' : S →+* WittVector p O}
    {τ' ξ : Fin n → O} {ξe : Fin r' → O}
    {ϖ : O} (hdiv : Ideal.span {admissibleMonomial C ξ} ≤ Ideal.span {ϖ})
    {ρ ρ' : TorsorCoordRing p C r' →+* O ⧸ Ideal.span {admissibleMonomial C ξ}}
    (hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ') (hA' : IsAdmissible V C τ' ξ)
    (hR : IsReduction C j ξ ξe (admissibleMonomial C ξ) ρ) (hR' : IsReduction C j' ξ ξe (admissibleMonomial C ξ) ρ')
    (hq : (Ideal.Quotient.factor hdiv).comp ρ = (Ideal.Quotient.factor hdiv).comp ρ') :
    ReductionEq C j j' ϖ := by
  refine ⟨fun s => ?_, fun i hi => ?_⟩
  · have h1 := RingHom.congr_fun hq (ofChartRing (p := p) (r' := r') C s)
    simp only [RingHom.comp_apply, ofChartRing] at h1
    rw [hR.1 s, hR'.1 s, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq] at h1
    rw [← neg_sub]
    exact (Ideal.neg_mem_iff _).2 h1
  · obtain ⟨l, hl, hρ⟩ := hR.2.1 i hi
    obtain ⟨l', hl', hρ'⟩ := hR'.2.1 i hi
    have h1 := RingHom.congr_fun hq
      (algebraMap _ _ (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))
    simp only [RingHom.comp_apply] at h1
    rw [hρ, hρ', Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at h1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
    have hv : V.v l' * V.v (WittVector.constantCoeff (j' (C.coord i))) =
        V.v (WittVector.constantCoeff (j' (C.coord i))) := by
      rw [← map_mul, hl', v_theta_coord_eq V C hL' hi, hA' i hi]
    have h0 : V.v (WittVector.constantCoeff (j' (C.coord i))) ≠ 0 :=
      fun h => theta_coord_ne_zero V C hL' hi (V.eq_zero _ h)
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.1 (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_of_v_eq_one V ((mul_eq_right₀ h0).1 hv))
    exact Ideal.mem_span_singleton'.2 ⟨u * c, by
      linear_combination (u * WittVector.constantCoeff (j (C.coord i))) * hc + u * hl - u * hl' +
        (WittVector.constantCoeff (j' (C.coord i)) - WittVector.constantCoeff (j (C.coord i))) * hu⟩

end MoveBallIsometry

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
