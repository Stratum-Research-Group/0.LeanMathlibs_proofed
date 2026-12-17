import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerModIdeal
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitPartReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem constantCoeff_mem_span_of_mem_span_teichmuller (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (ϖ : O)
    (hp : untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ)
    (x : WittVector p O)
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O))) :
    WittVector.constantCoeff x ∈ Ideal.span {ϖ} := by
  obtain ⟨hTm, hmul, -, -, -, -, hcong, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨a, w, -, hw, hξe⟩ := id hξ
  have ha : V.v a ≤ V.v ϖ := by
    have h1 : untiltNorm V ξ (WittVector.teichmuller p a) = untiltNorm V ξ (-((p : WittVector p O) * w)) :=
      hcong _ _ (by rw [sub_neg_eq_add, ← hξe]; exact Ideal.mem_span_singleton_self _)
    rw [hTm, neg_eq_neg_one_mul, hmul, hmul, hunit _ isUnit_one.neg, hunit _ hw, one_mul, mul_one] at h1
    rw [h1]; exact hp
  obtain ⟨c, hc⟩ := V.dvd_of_le a ϖ ha
  obtain ⟨u, z, hx'⟩ := Ideal.mem_span_pair.1 hx
  rw [← hx', hξe]
  simp only [map_add, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, zero_mul, add_zero]
  rw [hc]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))

theorem unitPart_of_norm_sub_teichmuller_le (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (ϖ t b ck : O)
    (ℓ ℓ' J : WittVector p O)
    (ha : WittVector.teichmuller p t * ℓ - J ∈ Ideal.span {ξ}) (hℓ : ℓ * ℓ' - 1 ∈ Ideal.span {ξ})
    (hb : ℓ - WittVector.teichmuller p b ∈
      Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)))
    (hc : untiltNorm V ξ (J - WittVector.teichmuller p ck) ≤ V.v ϖ * V.v ck) (hck : ck ≠ 0) (hϖ : V.v ϖ < 1)
    (hp : untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ) :
    ∃ la : O, la * t = ck ∧ b - la ∈ Ideal.span {ϖ} := by
  obtain ⟨hTm, hmul, hadd, hle, hzero, hle1, hcong, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hneg : ∀ x, untiltNorm V ξ (-x) = untiltNorm V ξ x := fun x => by
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  have hsub : ∀ x y, untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := fun x y => by
    rw [sub_eq_add_neg, ← hneg y]; exact hadd _ _
  have hℓ1 : untiltNorm V ξ ℓ = 1 := by
    have h1 : untiltNorm V ξ (ℓ * ℓ') = untiltNorm V ξ 1 := hcong _ _ hℓ
    rw [hmul, hunit _ isUnit_one] at h1
    by_contra hne
    have hlt : untiltNorm V ξ ℓ < 1 := lt_of_le_of_ne (hle1 ℓ) hne
    have : untiltNorm V ξ ℓ * untiltNorm V ξ ℓ' < 1 :=
      calc untiltNorm V ξ ℓ * untiltNorm V ξ ℓ' ≤ untiltNorm V ξ ℓ * 1 := by gcongr; exact hle1 ℓ'
        _ = untiltNorm V ξ ℓ := mul_one _
        _ < 1 := hlt
    exact absurd h1 (ne_of_lt this)
  have hck0 : V.v ck ≠ 0 := fun h => hck (V.eq_zero _ h)
  have hJ : untiltNorm V ξ J = V.v ck := by
    have hlt : untiltNorm V ξ (J - WittVector.teichmuller p ck) <
        untiltNorm V ξ (WittVector.teichmuller p ck) := by
      rw [hTm]; refine lt_of_le_of_lt hc ?_
      calc V.v ϖ * V.v ck < 1 * V.v ck := mul_lt_mul_of_pos_right hϖ (pos_iff_ne_zero.2 hck0)
        _ = V.v ck := one_mul _
    have e1 : untiltNorm V ξ (WittVector.teichmuller p ck) ≤
        max (untiltNorm V ξ J) (untiltNorm V ξ (J - WittVector.teichmuller p ck)) := by
      have := hsub J (J - WittVector.teichmuller p ck); rwa [sub_sub_cancel] at this
    have e2 : untiltNorm V ξ J ≤
        max (untiltNorm V ξ (J - WittVector.teichmuller p ck)) (untiltNorm V ξ (WittVector.teichmuller p ck)) := by
      have := hadd (J - WittVector.teichmuller p ck) (WittVector.teichmuller p ck)
      rwa [sub_add_cancel] at this
    rw [← hTm ck]
    refine le_antisymm (e2.trans (max_le hlt.le le_rfl)) ?_
    rcases le_max_iff.1 e1 with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  have hT : V.v t = V.v ck := by
    have h1 : untiltNorm V ξ (WittVector.teichmuller p t * ℓ) = untiltNorm V ξ J := hcong _ _ ha
    rw [hmul, hℓ1, mul_one, hTm, hJ] at h1; exact h1
  obtain ⟨la, hla⟩ := V.dvd_of_le ck t hT.ge
  refine ⟨la, by rw [hla, mul_comm], ?_⟩
  have hkey : WittVector.teichmuller p t * (WittVector.teichmuller p b - WittVector.teichmuller p la) =
      (WittVector.teichmuller p t * ℓ - J) + (J - WittVector.teichmuller p ck) -
        WittVector.teichmuller p t * (ℓ - WittVector.teichmuller p b) := by
    rw [hla, map_mul]; ring
  have hbn : untiltNorm V ξ (ℓ - WittVector.teichmuller p b) ≤ V.v ϖ := (hle _ _).2 hb
  have h0 : untiltNorm V ξ (WittVector.teichmuller p t * ℓ - J) = 0 := (hzero _).2 ha
  have hbound : untiltNorm V ξ (WittVector.teichmuller p t) *
      untiltNorm V ξ (WittVector.teichmuller p b - WittVector.teichmuller p la) ≤ V.v t * V.v ϖ := by
    rw [← hmul, hkey]
    refine (hsub _ _).trans (max_le ((hadd _ _).trans (max_le ?_ ?_)) ?_)
    · rw [h0]; exact zero_le
    · rw [hT, mul_comm]; exact hc
    · rw [hmul, hTm]; gcongr
  rw [hTm] at hbound
  have ht0 : V.v t ≠ 0 := by rw [hT]; exact hck0
  have hle' : untiltNorm V ξ (WittVector.teichmuller p b - WittVector.teichmuller p la) ≤ V.v ϖ :=
    le_of_mul_le_mul_left hbound (pos_iff_ne_zero.2 ht0)
  have := constantCoeff_mem_span_of_mem_span_teichmuller V hξ ϖ hp _ ((hle _ _).1 hle')
  simpa only [map_sub, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller] using this

theorem sub_mem_span_of_eq_cast {V : PerfectCompleteValuation p O} {ξ ξ' : WittVector p O} (h : ξ = ξ') (a b : WittVector p O)
    (u : UntiltField V ξ')
    (ha : algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ a) = cast (congrArg (UntiltField V) h.symm) u)
    (hb : u = algebraMap (UntiltRing V ξ') (UntiltField V ξ') (Ideal.Quotient.mk _ b)) : a - b ∈ Ideal.span {ξ'} := by
  subst h; subst hb
  rw [cast_eq] at ha
  exact Ideal.Quotient.eq.1 (IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ) ha)

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem sub_teichmuller_mem_of_correspondModUniformizer (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) {AA : Subalgebra Λ K} {AAb : Subalgebra kb Kb}
    (Kap : AA → AAb → Prop)
    (hκc : ∀ (a : AA) (b : AAb) (x : D.R) (xb : D.Rb) (s s' : D.S), Kap a b → (x : K) = a → (xb : Kb) = b →
      D.ι x = Ideal.Quotient.mk _ s → D.ιb xb = Ideal.Quotient.mk _ s' →
      s - s' ∈ Ideal.span {(p : D.S), ∏ i, D.C.coord i ^ D.C.α i})
    (g : AA) (hb : AAb) (gR : D.R) (hgR : (gR : K) = g) (hbR hbR' : D.Rb) (hhbR : (hbR : Kb) = hb)
    (hinv : hbR * hbR' = 1) (hKg : Kap g hb)
    (j : D.S →+* WittVector p O) (τ : D.S →+* O) (φ : D.Rb →+* O) (I : Ideal (WittVector p O))
    (hjI : ∀ s ∈ Ideal.span {(p : D.S), ∏ i, D.C.coord i ^ D.C.α i}, j s ∈ I)
    (hcorr : ∀ s, j s - WittVector.teichmuller p (τ s) ∈ I) (hτ : UnderlyingPoint.AgreesModP D φ τ)
    (y : D.R) (sy : D.S) (hsy : D.ι y = Ideal.Quotient.mk _ sy) (yb : D.Rb) (m : ℕ) (a : AA) (b : AAb)
    (ha : (y : K) * (g : K) ^ m = a) (hb' : (yb : Kb) * (hb : Kb) ^ m = b) (hK : Kap a b) :
    j sy - WittVector.teichmuller p (φ yb) ∈ I := by
  obtain ⟨sg, hsg⟩ := Ideal.Quotient.mk_surjective (D.ι gR)
  obtain ⟨shb, hshb⟩ := Ideal.Quotient.mk_surjective (D.ιb hbR)
  obtain ⟨syb, hsyb⟩ := Ideal.Quotient.mk_surjective (D.ιb yb)
  have h1 := hκc a b (y * gR ^ m) (yb * hbR ^ m) (sy * sg ^ m) (syb * shb ^ m) hK
    (by rw [← ha, ← hgR, Subalgebra.coe_mul, Subalgebra.coe_pow])
    (by rw [← hb', ← hhbR, Subalgebra.coe_mul, Subalgebra.coe_pow])
    (by simp only [map_mul, map_pow, hsy, ← hsg]) (by simp only [map_mul, map_pow, ← hsyb, ← hshb])
  have h2 := hκc g hb gR hbR sg shb hKg hgR hhbR hsg.symm hshb.symm
  have e1 := hcorr syb
  have e2 := hcorr shb
  rw [hτ yb syb hsyb] at e1
  rw [hτ hbR shb hshb] at e2
  have h1' : j (sy * sg ^ m) - j (syb * shb ^ m) ∈ I := by rw [← map_sub]; exact hjI _ h1
  have h2' : j sg - j shb ∈ I := by rw [← map_sub]; exact hjI _ h2
  have q1 := Ideal.Quotient.eq.2 h1'
  have q2 := Ideal.Quotient.eq.2 h2'
  have q3 := Ideal.Quotient.eq.2 e1
  have q4 := Ideal.Quotient.eq.2 e2
  simp only [map_mul, map_pow] at q1
  rw [q2, q4, q3] at q1
  have h3 : φ hbR * φ hbR' = 1 := by rw [← map_mul, hinv, map_one]
  have h4 : WittVector.teichmuller p (φ hbR) * WittVector.teichmuller p (φ hbR') = 1 := by
    rw [← map_mul, h3, map_one]
  have hu : IsUnit (Ideal.Quotient.mk I (WittVector.teichmuller p (φ hbR))) :=
    IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (WittVector.teichmuller p (φ hbR')))
      (by rw [← map_mul, h4, map_one])
  exact Ideal.Quotient.eq.1 ((hu.pow m).mul_right_cancel q1)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitPartReading
