import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ChartPointCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem exists_liesOnChart_near_of_chartDistance_lt (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S') (hDel : IsJacobianDeterminant V L Del)
    (hAC : MonicPolynomialsHaveRoots V) (P₁ : S' →+* WittVector p O) (j₂ : S →+* WittVector p O) (τ₁ τ₂' : Fin n → O) (h₁ : IsLift V C' P₁ τ₁)
    (hτ₂ : IsLift V C j₂ τ₂') (hsc : IsNear V C (P₁.comp L.Φ) j₂)
    (hd : chartDistance V C (P₁.comp L.Φ) j₂ < untiltNorm V (P₁ (C'.definingEquation p)) (P₁ Del) ^ 2) :
    ∃ Q', LiesOnChart V C' Q' ∧ LiesOver C C' L.Φ Q' j₂ ∧ IsNear V C' P₁ Q' ∧ chartDistance V C' P₁ Q' < 1 := by
  classical
  obtain ⟨τ, J, J', E, h, h', hτ, hJ, hJ', hE0, hEt, hEs, hh, hh', hsub, hu⟩ := exists_formalExpansionMaps_of_isLift V C C' L P₁ τ₁ h₁
  have hd₁ : IsDistinguished V (P₁ (C'.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' P₁ τ₁ h₁
  have hd₂ : IsDistinguished V (j₂ (C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j₂ τ₂' hτ₂
  set ξ₂ := j₂ (C.definingEquation p) with hξ₂
  set m := untiltNorm V (P₁ (C'.definingEquation p)) (P₁ Del) with hm
  have hm1 : m ≤ 1 := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₁).2.2.2.2.2.1 _
  have hm21 : m ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hm1
  have hjac : jacobianDet E = P₁ Del := hDel P₁ τ₁ J' E h₁ hJ' hE0 hEt
  have hcc : MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = P₁ L.v * P₁ (C'.definingEquation p) := by
    rw [← hh, hJ.1, RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
  have hJm : untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (jacobianDet E) = m := by
    rw [hcc, hjac, untiltNorm_congr V (span_singleton_isUnit_mul (L.v_unit.map P₁))]
  obtain ⟨ε, ψ, hψ, hspψ, hψc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V n S hAC C (P₁.comp L.Φ) j₂ τ τ₂' J
    hτ hτ₂ hJ hsc (lt_of_lt_of_le hd hm21)
  have hI : Ideal.span {ψ (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} = Ideal.span {ξ₂} := by
    rw [← hh, hspψ]
  have hψc' : ∀ s, j₂ s - ψ (J s) ∈ Ideal.span {ξ₂} := hψc
  have hrad : ballRadius V ε = chartDistance V C (P₁.comp L.Φ) j₂ := by
    obtain ⟨hl, hdv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V n S C (P₁.comp L.Φ) τ J ε ψ hτ hJ hψ
    rw [← hdv]
    refine (chartDistance_congr V _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C _ τ hl) hspψ.symm (fun s => ?_)).symm
    have := hψc s
    rw [← hspψ] at this
    exact this
  have hrad2 : ballRadius V ε < untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (jacobianDet E) ^ 2 := by
    rw [hJm, hrad]; exact hd
  obtain ⟨ε', ψ', hψ', hrad', hsp', hE', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.existsUniqueBallPreimage V n hAC _ _ h h' (J' L.v) E
    hτ.2.2 h₁.2.2 hE0 hu hsub ε ψ hψ hrad2
  rw [hJm] at hrad'
  obtain ⟨hQ', hdQ'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V n S' C' P₁ τ₁ J' ε' ψ' h₁ hJ' hψ'
  have hQFF : Ideal.span {ψ' (J' (C'.definingEquation p))} = Ideal.span {ξ₂} := by rw [hh', hsp', hI]
  have hE'' : ∀ i, ψ' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {ξ₂} := fun i => hI ▸ hE' i
  have hrε : ballRadius V ε < 1 := by rw [hrad]; exact lt_of_lt_of_le hd hm21
  have hrε' : ballRadius V ε' < 1 := by
    have h1 : ballRadius V ε' * m < m * m := by
      calc ballRadius V ε' * m ≤ ballRadius V ε := hrad'
        _ < m ^ 2 := by rw [hrad]; exact hd
        _ = m * m := sq m
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right h1 (by positivity)) hm1
  set Q' : S' →+* WittVector p O := ψ'.toRingHom.comp J' with hQdef
  have hQ'apply : ∀ s', Q' s' = ψ' (J' s') := fun _ => rfl
  have ht : ∀ i, (Q'.comp L.Φ) (C.coord i) - j₂ (C.coord i) ∈ Ideal.span {ξ₂} := by
    intro i
    have e1 : (Q'.comp L.Φ) (C.coord i) = P₁ (L.Φ (C.coord i)) + P₁ (L.Φ (C.logFactor i)) * ψ' (E i) := by
      rw [RingHom.comp_apply, hQ'apply, hEt i, map_add, map_mul]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have e2 : ψ (J (C.coord i)) = P₁ (L.Φ (C.coord i)) + P₁ (L.Φ (C.logFactor i)) * WittVector.teichmuller p (ε i) := by
      rw [hJ.2 i, map_add, map_mul, hψ.2 i]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, RingHom.comp_apply]
    have h3 : (Q'.comp L.Φ) (C.coord i) - j₂ (C.coord i) =
        P₁ (L.Φ (C.logFactor i)) * (ψ' (E i) - WittVector.teichmuller p (ε i)) - (j₂ (C.coord i) - ψ (J (C.coord i))) := by
      rw [e1, e2]; ring
    rw [h3]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hE'' i)) (hψc' (C.coord i))
  have hs : ∀ s, untiltNorm V ξ₂ ((Q'.comp L.Φ) s - j₂ s) ≤ max (ballRadius V ε') (ballRadius V ε) := by
    intro s
    have e : (Q'.comp L.Φ) s - j₂ s =
        (ψ' (J' (L.Φ s)) - MvPowerSeries.constantCoeff (J' (L.Φ s))) -
        ((ψ (J s) - MvPowerSeries.constantCoeff (J s)) + (j₂ s - ψ (J s))) := by
      rw [hJ'.1, hJ.1]; simp only [RingHom.comp_apply]; rw [hQ'apply]; ring
    rw [e]
    refine le_trans (untiltNorm_sub_le V hd₂ _ _) (max_le_max (untiltNorm_sub_constantCoeff_le_ballRadius V hψ' hd₂ _) ?_)
    obtain ⟨-, -, hadd, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
    refine le_trans (hadd _ _) (max_le (untiltNorm_sub_constantCoeff_le_ballRadius V hψ hd₂ _) ?_)
    rw [untiltNorm_eq_zero_of_mem_span V hd₂ (hψc' s)]; positivity
  obtain ⟨c, hc⟩ := V.exists_val (max (max (ballRadius V ε') (ballRadius V ε)) (1/2)) (by positivity)
    (max_le (max_le hrε'.le hrε.le) (by norm_num))
  have hvc : V.v c < 1 := by rw [hc]; exact max_lt (max_lt hrε' hrε) (by norm_num)
  obtain ⟨-, -, -, hle, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
  have hag := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt.sub_mem_span_distinguished_of_coord_sub_mem V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hd₂ C (Q'.comp L.Φ)
    j₂ ht c hvc
    (fun s => (hle _ c).1 (by rw [hc]; exact le_trans (hs s) (le_max_left _ _)))
  refine ⟨Q', ⟨_, hQ'⟩, ⟨hQFF, hag⟩, isNear_of_untiltNorm_sub_le V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' _ _ hQ') hrε' fun s => ?_, hdQ' ▸ hrε'⟩
  rw [untiltNorm_congr V (show Ideal.span {Q' (C'.definingEquation p)} = _ from hQFF), ← hJ'.1 s]
  exact untiltNorm_sub_constantCoeff_le_ballRadius V hψ' hd₂ _

variable {V}

theorem hasNearbyCorrespondingLift_of_jacobianData (hAC : MonicPolynomialsHaveRoots V) {b : Bool} {Co Cs : StrictLogChart p n S} (ht : IsTiltRelated b Co Cs) {κ ks Ks : Type u} [Field κ]
    [CommRing ks] [Field Ks] [Algebra ks Ks] {ss : DoubleChartSide p Cs κ ks Ks} {Rs : Subalgebra ks Ks} {sc : LogLiftChart ss Rs}
    (jd : JacobianData V b sc Co) : HasNearbyCorrespondingLift V b sc Co := by
  intro jo js js' h hs' ho
  obtain ⟨jp, hp⟩ := exists_areCorrespondingPoints_left hAC jd.tilt' hs'
  have h1 := hp.comp_logLift jd.Lo sc.L jd.sameΦ
  have ho' := liesOver_comp_logLift sc.L ho
  have hn : IsNear V Cs (js'.comp sc.L.Φ) js := isNear_of_sub_mem_span V fun s => by rw [← neg_sub]; exact neg_mem (ho'.2 s)
  have h0 : chartDistance V Cs (js'.comp sc.L.Φ) js = 0 :=
    chartDistance_eq_zero_of_sub_mem_span V h.2.1.isDistinguished_definingEquation fun s => by rw [← neg_sub]; exact neg_mem (ho'.2 s)
  obtain ⟨c1, -, c3⟩ := h1.isNear_and_max_chartDistance_monomial_eq hAC ht h hn (by rw [h0]; exact zero_lt_one)
  rw [h0, max_eq_right (zero_le : (0 : ℝ≥0) ≤ _)] at c3
  obtain ⟨τ₁, a1⟩ := id hp.1
  obtain ⟨τ₂, a2⟩ := id h.1
  obtain ⟨e1, e2⟩ := jd.normO jp τ₁ a1 hp.1.isDistinguished_definingEquation
  have e3 : normAt V Cs (js'.comp sc.L.Φ) Cs.monomial = normAt V (sc.twistedChart Co) jp sc.C'.monomial := by
    rw [hp.normAt_monomial_eq jd.tilt', normAt_comp_logLift, StrictLogChart.monomial, sc.L.hπ, normAt, map_mul, (ChartDistanceProperties.untiltNormIsValuation V _ hs'.isDistinguished_definingEquation).2.1,
      (ChartDistanceProperties.untiltNormIsValuation V _ hs'.isDistinguished_definingEquation).2.2.2.2.2.2.2.2.2.1 _ (sc.L.wπ_unit.map js'), mul_one]; rfl
  obtain ⟨Q, q1, q2, q3, q4⟩ := exists_liesOnChart_near_of_chartDistance_lt V Co (sc.twistedChart Co) jd.Lo jd.Del jd.tieO hAC jp jo τ₁ τ₂ a1 a2 (by rw [jd.sameΦ]; exact c1) (by
    rw [jd.sameΦ, e1]
    exact ((le_max_left _ _).trans (c3.trans e3).le).trans_lt e2)
  rw [jd.sameΦ] at q2
  exact ⟨Q, jp, q1, q2, hp, q3, q4⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
