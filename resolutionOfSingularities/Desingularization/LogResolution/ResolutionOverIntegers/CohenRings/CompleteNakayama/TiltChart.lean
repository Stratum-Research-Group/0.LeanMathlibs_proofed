import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

def IsJacobianDeterminant {C : StrictLogChart p n S} {C' : StrictLogChart p n S'} (L : LogLift p C C') (Del : S') : Prop :=
  ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    IsLift V C' j' τ' → IsFormalExpansionMap C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
    (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i) →
    jacobianDet E = j' Del

def JacobianNormEqMonomial (C' : StrictLogChart p n S') (Del : S') (μ : Fin n → ℕ) : Prop :=
  ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
    untiltNorm V (j' (C'.definingEquation p)) (j' Del) = untiltNorm V (j' (C'.definingEquation p)) (j' (∏ l, C'.coord l ^ μ l)) ∧
    untiltNorm V (j' (C'.definingEquation p)) (j' (∏ l, C'.coord l ^ C'.α l)) < untiltNorm V (j' (C'.definingEquation p)) (j' (∏ l, C'.coord l ^ μ l)) ^ 2

def IsWeaklyBirational {C : StrictLogChart p n S} {C' : StrictLogChart p n S'} (L : LogLift p C C') : Prop :=
  ∀ (s' : S') (K : ℕ), ∃ (u : S') (s s₁ : S) (N M : ℕ) (w y : S'),
    u * w - L.Φ (∏ l, C.coord l ^ C.α l) ^ M ∈ Ideal.span {C'.definingEquation p} ∧
    L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u - L.Φ s₁ ∈ Ideal.span {C'.definingEquation p} ∧
    L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u * (s' - (∏ l, C'.coord l ^ C'.α l) ^ K * y) - L.Φ s ∈ Ideal.span {C'.definingEquation p}

omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
theorem tiltChart_definingEquation (C : StrictLogChart p n S) : (tiltChart C).definingEquation p = (p : S) := by
  simp [StrictLogChart.definingEquation, tiltChart]

omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
@[simp] theorem tiltChart_coord (C : StrictLogChart p n S) (i : Fin n) : (tiltChart C).coord i = C.coord i := rfl

omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
@[simp] theorem tiltChart_exponent (C : StrictLogChart p n S) : (tiltChart C).α = C.α := rfl

theorem v_boundaryMonomialAt_comp_toRingHom {C : StrictLogChart p n S} {C' : StrictLogChart p n S'} (L : LogLift p C C') (τ : S' →+* O) :
    V.v (boundaryMonomialAt C (τ.comp L.Φ)) = V.v (boundaryMonomialAt C' τ) := by
  have hx : boundaryMonomialAt C (τ.comp L.Φ) = boundaryMonomialAt C' τ * τ L.wπ := by
    have := congrArg τ L.hπ
    simpa [map_prod, map_pow, map_mul, boundaryMonomialAt] using this
  rw [hx, map_mul, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.v_eq_one_of_isUnit V (L.wπ_unit.map τ), mul_one]

theorem tiltDist_self (C : StrictLogChart p n S) (τ : S →+* O) : tiltDist V C τ τ = 0 := by
  unfold tiltDist; simp

theorem chartDistance_eq_zero_of_sub_mem_span {C : StrictLogChart p n S} {j j' : S →+* WittVector p O} (hd : IsDistinguished V (j' (C.definingEquation p)))
    (h : ∀ s, j' s - j s ∈ Ideal.span {j' (C.definingEquation p)}) : chartDistance V C j j' = 0 := by
  unfold chartDistance
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (by positivity)
  rw [untiltNorm_eq_zero_of_mem_span V hd (h _), zero_div]

theorem untiltNorm_apply_prod_pow_coord {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ : S →+* O} {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ)
    (h : ∀ l, j (C.coord l) - WittVector.teichmuller p (τ (C.coord l)) ∈ Ideal.span {ξ}) (μ : Fin n → ℕ) :
    untiltNorm V ξ (j (∏ l, C.coord l ^ μ l)) = V.v (τ (∏ l, C.coord l ^ μ l)) := by
  obtain ⟨hT, -, -, -, -, -, hcongr, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  rw [map_prod, untiltNorm_prod V hξ, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, untiltNorm_pow V hξ, map_pow, map_pow, hcongr _ _ (h l), hT]

theorem corresponds_of_isTeichmullerLift {C : StrictLogChart p n S} {τ : S →+* O} {jT : S →+* WittVector p O} (hAC : MonicPolynomialsHaveRoots V)
    (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (hT : IsTeichmullerLift C τ jT) : Corresponds V C jT τ := by
  obtain ⟨hL, hD⟩ := teichmullerLiftIsChartLift V n S C τ jT hτ hT
  refine (correspondenceIffNearTeichmullerLift_of_untiltNormIsValuation V n S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC C jT jT _ τ hL hD hτ hT).2
    ⟨isNear_of_sub_mem_span V (fun s => by simp), ?_⟩
  rw [chartDistance_eq_zero_of_sub_mem_span V hD (fun s => by simp)]; positivity

theorem constantCoeff_apply_of_isTeichmullerLift {C : StrictLogChart p n S} {τ : S →+* O} {jT : S →+* WittVector p O}
    (hT : IsTeichmullerLift C τ jT) (s : S) :
    WittVector.constantCoeff (jT s) = τ s := by
  rw [← hT.1]; rfl

theorem exists_isLift_comp_toRingHom {C : StrictLogChart p n S} {C' : StrictLogChart p n S'} (L : LogLift p C C') {P : S' →+* WittVector p O}
    {τ' : Fin n → O}
    (hP : IsLift V C' P τ') : ∃ τ, IsLift V C (P.comp L.Φ) τ := by
  obtain ⟨τ, -, -, -, -, -, hτ, -⟩ := exists_formalExpansionMaps_of_isLift V C C' L P τ' hP
  exact ⟨τ, hτ⟩

theorem correspondenceDistanceOfUniformNear (S : Type u) [CommRing S] : CorrespondenceDistanceOfUniformNear V n S :=
  correspondenceDistanceOfUniformNear_of_untiltNormIsValuation V n S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V n S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S))
    (existsUniqueTeichmullerLift n S) (teichmullerLiftIsChartLift V n S) (correspondenceIffNearTeichmullerLift_of_untiltNormIsValuation V n S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V))

theorem isNear_iff_tiltUniformlyNear_of_cofactor_eq_zero {C : StrictLogChart p n S} (hg : C.g = 0) (j j' : S →+* WittVector p O) :
    IsNear V C j j' ↔ TiltUniformlyNear V (WittVector.constantCoeff.comp j) (WittVector.constantCoeff.comp j') := by
  have hFF : ∀ k : S →+* WittVector p O, k (C.definingEquation p) = (p : WittVector p O) := fun k => by
    rw [definingEquation_eq_of_cofactor_eq_zero hg, map_natCast]
  constructor
  · intro h
    obtain ⟨ϖ, hϖ, hs⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear h
    refine ⟨ϖ, hϖ, fun s => ?_⟩
    have hm := hs s
    rw [hFF] at hm
    have := v_le_of_mem_span_singleton V (EveryPointCorrespondsToTilt.constantCoeff_mem_span_of_mem_span_teichmuller_natCast ϖ _ hm)
    simpa [map_sub] using this
  · rintro ⟨ϖ, hϖ, hs⟩
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span ϖ hϖ fun s => ?_
    rw [hFF]
    apply EveryPointCorrespondsToTilt.mem_span_teichmuller_natCast_of_constantCoeff_mem
    obtain ⟨d, hd⟩ := V.dvd_of_le _ ϖ (hs s)
    refine Ideal.mem_span_singleton'.2 ⟨d, ?_⟩
    simp only [map_sub, RingHom.comp_apply] at hd ⊢
    rw [hd, mul_comm]

theorem sub_mem_span_of_isNear_of_chartDistance_lt (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S')
    (hDel : IsJacobianDeterminant V L Del) (hAC : MonicPolynomialsHaveRoots V)
    (Q₁ Q₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O) (h₁ : IsLift V C' Q₁ τ₁)
    (h₂ : IsLift V C' Q₂ τ₂)
    (hsp : Ideal.span {Q₂ (C'.definingEquation p)} = Ideal.span {Q₁ (C'.definingEquation p)})
    (ht : ∀ i, Q₁ (L.Φ (C.coord i)) - Q₂ (L.Φ (C.coord i)) ∈ Ideal.span {Q₁ (C'.definingEquation p)})
    (hsc : IsNear V C' Q₁ Q₂) (hd : chartDistance V C' Q₁ Q₂ < untiltNorm V (Q₁ (C'.definingEquation p)) (Q₁ Del)) :
    ∀ s', Q₁ s' - Q₂ s' ∈ Ideal.span {Q₁ (C'.definingEquation p)} := by
  classical
  obtain ⟨τ, J, J', E, h, h', hτ, hJ, hJ', hE0, hEt, hEs, hh, hh', hsub, hu⟩ := exists_formalExpansionMaps_of_isLift V C C' L Q₁ τ₁ h₁
  have hd₁ : IsDistinguished V (Q₁ (C'.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' Q₁ τ₁ h₁
  set ξ := Q₁ (C'.definingEquation p) with hξ
  set m := untiltNorm V ξ (Q₁ Del) with hm
  have hmpos : 0 < m := lt_of_le_of_lt (by positivity) hd
  have hjac : jacobianDet E = Q₁ Del := hDel Q₁ τ₁ J' E h₁ hJ' hE0 hEt
  have hcc : MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = Q₁ L.v * ξ := by
    rw [← hh, hJ.1, RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
  have hJm : untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (jacobianDet E) = m := by
    rw [hcc, hjac, untiltNorm_congr V (span_singleton_isUnit_mul (L.v_unit.map Q₁))]
  have hI : Ideal.span {((constantCoeffAlgHom : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h))} = Ideal.span {ξ} := by
    rw [constantCoeffAlgHom_apply, hcc, span_singleton_isUnit_mul (L.v_unit.map Q₁)]
  have hr0 : ballRadius V (fun _ : Fin n => (0 : O)) = 0 := ballRadius_eq_zero_of_forall V (fun _ => by simp)
  obtain ⟨ε', ψ', -, -, -, -, huniq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.existsUniqueBallPreimage V n hAC _ _ h h' (J' L.v) E hτ.2.2
    h₁.2.2 hE0 hu hsub (fun _ => 0) constantCoeffAlgHom (isOpenUnitBallPoint_constantCoeffAlgHom V) (by rw [hJm, hr0]; positivity)
  rw [hJm, hI] at huniq
  have hc0 := huniq (fun _ => 0) constantCoeffAlgHom (isOpenUnitBallPoint_constantCoeffAlgHom V) (by rw [hr0]; exact hmpos)
    (by rw [constantCoeffAlgHom_apply, ← hh', hJ'.1])
    (fun i => by rw [constantCoeffAlgHom_apply, hE0 i, WittVector.teichmuller_zero, sub_zero]; exact Ideal.zero_mem _)
  obtain ⟨ε₂, ψ₂, hψ₂, hsp₂, hc₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V n S' hAC C' Q₁ Q₂ τ₁ τ₂ J' h₁ h₂ hJ' hsc
    (lt_of_lt_of_le hd (((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₁).2.2.2.2.2.1 _))
  rw [hsp] at hsp₂ hc₂
  have hrad₂ : ballRadius V ε₂ = chartDistance V C' Q₁ Q₂ := by
    obtain ⟨hl, hdv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V n S' C' Q₁ τ₁ J' ε₂ ψ₂ h₁ hJ' hψ₂
    rw [← hdv]
    refine (chartDistance_congr V _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' _ τ₁ hl) (by rw [hsp, ← hsp₂]; rfl)
      (fun s => ?_)).symm
    have := hc₂ s
    rw [← hsp₂] at this
    exact this
  have hE₂ : ∀ i, ψ₂ (E i) ∈ Ideal.span {ξ} := by
    intro i
    have e1 : ψ₂ (J' (L.Φ (C.coord i))) = Q₁ (L.Φ (C.coord i)) + Q₁ (L.Φ (C.logFactor i)) * ψ₂ (E i) := by
      rw [hEt i, map_add, map_mul]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have h3 : Q₁ (L.Φ (C.logFactor i)) * ψ₂ (E i) =
        -((Q₁ (L.Φ (C.coord i)) - Q₂ (L.Φ (C.coord i))) + (Q₂ (L.Φ (C.coord i)) - ψ₂ (J' (L.Φ (C.coord i))))) := by
      rw [e1]; ring
    have hne := untiltNorm_logFactor_ne_zero V hτ hd₁ i
    simp only [RingHom.comp_apply] at hne
    refine mem_span_of_mul_mem_of_untiltNorm_ne_zero V hd₁ hne ?_
    rw [h3]
    exact (Ideal.neg_mem_iff _).2 (Ideal.add_mem _ (ht i) (hc₂ _))
  have hc2 := huniq ε₂ ψ₂ hψ₂ (by rw [hrad₂]; exact hd) (by rw [← hh', hsp₂])
    (fun i => by rw [WittVector.teichmuller_zero, sub_zero]; exact hE₂ i)
  have hz : ∀ k, V.v (ε₂ k) = 0 := by
    intro k
    have hm' : WittVector.teichmuller p (ε₂ k) ∈ Ideal.span {ξ} := by
      have := Ideal.sub_mem _ (hc2 k) (hc0 k)
      rwa [WittVector.teichmuller_zero, sub_sub_sub_cancel_right, sub_zero] at this
    obtain ⟨hT, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₁
    rw [← hT]; exact untiltNorm_eq_zero_of_mem_span V hd₁ hm'
  have hrz : ballRadius V ε₂ = 0 := ballRadius_eq_zero_of_forall V hz
  intro s'
  have hpc := untiltNorm_sub_constantCoeff_le_ballRadius V hψ₂ hd₁ (J' s')
  rw [hrz, hJ'.1] at hpc
  have hm1 := mem_span_of_untiltNorm_eq_zero V hd₁ (le_antisymm hpc (by positivity))
  have e : Q₁ s' - Q₂ s' = -(ψ₂ (J' s') - Q₁ s') - (Q₂ s' - ψ₂ (J' s')) := by ring
  rw [e]
  exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 hm1) (hc₂ s')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance
