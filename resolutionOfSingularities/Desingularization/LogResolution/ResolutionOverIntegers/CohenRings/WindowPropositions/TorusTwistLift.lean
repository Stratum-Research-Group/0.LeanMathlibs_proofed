import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedUntiltPoints
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem torusTwistLiftOfGradedChart (Vp : PerfectCompleteValuation p O) (n : ℕ) (S : Type u) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusTwistLiftOfGradedChart Vp n S := by
  classical
  intro C J 𝒢 c j τ hj
  have lift : ∀ {g gc : S →+* WittVector p O} {σ : Fin n → O}, IsLift Vp C g σ →
      (∀ u s, s ∈ 𝒢.𝒜 u → gc s = ((∏ k, c k ^ u k : (WittVector p O)ˣ) : WittVector p O) * g s) → IsLift Vp C gc σ :=
    fun hg hm => ⟨fun i hi => by
      obtain ⟨w, hw, hw'⟩ := hg.1 i hi
      exact ⟨((∏ k, c k ^ 𝒢.wt i k : (WittVector p O)ˣ) : WittVector p O) * w, (Units.isUnit _).mul hw,
        by rw [hm _ _ (𝒢.ht i), hw']; ring⟩, hg.2⟩
  obtain ⟨jc, hm, hjc⟩ := exists_twisted_isLift 𝒢 c hj
  have hFF : jc (C.definingEquation p) = j (C.definingEquation p) := by rw [hm 0 _ 𝒢.equation_mem_zero]; simp
  refine ⟨jc, hm, hjc, hFF, fun j' jc' τ' hj' hm' => chartDistance_eq_and_isNear_of_twist 𝒢 c hj' hjc (lift hj' hm') hm hm', fun hc => ⟨?_, ?_⟩⟩
  · obtain ⟨ϖ, hx, hmax⟩ := (insert (∏ i, τ i ^ C.α i)
      (Finset.univ.image fun k => WittVector.constantCoeff ((c k : WittVector p O) - 1))).exists_max_image Vp.v (by simp)
    have h1 : Vp.v ϖ < 1 := by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hj.2.2
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        exact hc k
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span ϖ h1 fun s => ?_
    set I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p ϖ, jc (C.definingEquation p)} with hI
    have hF : jc (C.definingEquation p) ∈ I := Ideal.subset_span (by simp)
    have hxa : ∀ {g : S →+* WittVector p O}, IsLift Vp C g τ → g C.monomial ∈ I := fun hg => by
      obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hg
      rw [StrictLogChart.monomial, hW]; exact Ideal.mul_mem_right _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.teichmuller_mem_span_teichmuller_of_v_le (hmax _ (by simp)))
    have hp : ((p : ℕ) : WittVector p O) ∈ I := by
      have e : ((p : ℕ) : WittVector p O) = jc (C.definingEquation p) + jc C.monomial * jc C.g := by
        rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast]; ring
      rw [e]; exact I.add_mem hF (I.mul_mem_right _ (hxa hjc))
    have hcc : ∀ {g : S →+* WittVector p O}, g C.monomial ∈ I → ∀ s ∈ C.completionIdeal ^ 1, g s ∈ I := fun {g} hg s hs => by
      rw [pow_one] at hs
      refine (Ideal.span_le.2 ?_ : C.completionIdeal ≤ I.comap g) hs
      rintro _ (rfl | rfl)
      · show g _ ∈ I
        rw [map_natCast]; exact hp
      · exact hg
    have hk : ∀ k, Units.map (Ideal.Quotient.mk I).toMonoidHom (c k) = 1 := fun k => by
      refine Units.ext ((Ideal.Quotient.eq (y := 1)).2 ?_)
      set a : WittVector p O := (c k : WittVector p O) - 1 with ha
      have h2 : a - WittVector.teichmuller p (WittVector.constantCoeff a) ∈ Ideal.span {((p : ℕ) : WittVector p O)} := by
        rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub]
        simp [WittVector.constantCoeff]
      have h3 := I.add_mem ((Ideal.span_singleton_le_iff_mem _).2 hp h2)
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.teichmuller_mem_span_teichmuller_of_v_le (hmax (WittVector.constantCoeff a) (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, by simp, rfl⟩))))
      rwa [sub_add_cancel] at h3
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom.induction_homogeneous_of_mem_completionIdeal_pow 𝒢 1 (fun s => jc s - j s ∈ I)
      (fun s hs => I.sub_mem (hcc (hxa hjc) s hs) (hcc (hxa hj) s hs)) (fun u s hs => ?_) (fun a b ha hb => ?_) s
    · have h4 : Units.map (Ideal.Quotient.mk I).toMonoidHom (∏ k, c k ^ u k) = 1 := by
        simp only [map_prod, map_zpow, hk, one_zpow, Finset.prod_const_one]
      have h5 : ((∏ k, c k ^ u k : (WittVector p O)ˣ) : WittVector p O) - 1 ∈ I :=
        (Ideal.Quotient.eq (y := 1)).1 (congrArg Units.val h4)
      rw [hm u s hs, ← sub_one_mul]
      exact I.mul_mem_right _ h5
    · show jc (a + b) - j (a + b) ∈ I
      rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem ha hb
  · obtain ⟨-, hM, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp n S C j τ hj)
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    rw [hFF]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [hm _ _ (𝒢.ht i), ← sub_one_mul, hM]
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
