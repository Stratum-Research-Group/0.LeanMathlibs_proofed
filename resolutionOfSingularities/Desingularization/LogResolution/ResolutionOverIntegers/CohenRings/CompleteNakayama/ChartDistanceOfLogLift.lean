import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem isNear_and_chartDistance_mul_le_of_logLift (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S')
    (hDel : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O)
      (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      IsLift V C' j' τ' → IsFormalExpansionMap C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i) → jacobianDet E = j' Del)
    (hbir : ∀ (s' : S') (K : ℕ), ∃ (u : S') (s s₁ : S) (N M : ℕ) (w y : S'),
      u * w - L.Φ (∏ l, C.coord l ^ C.α l) ^ M ∈ Ideal.span {C'.definingEquation p} ∧
      L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u - L.Φ s₁ ∈ Ideal.span {C'.definingEquation p} ∧
      L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u * (s' - (∏ l, C'.coord l ^ C'.α l) ^ K * y) - L.Φ s ∈ Ideal.span {C'.definingEquation p})
    (hAC : MonicPolynomialsHaveRoots V)
    (P₁ P₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O) (h₁ : IsLift V C' P₁ τ₁) (h₂ : IsLift V C' P₂ τ₂)
    (hsc : IsNear V C (P₁.comp L.Φ) (P₂.comp L.Φ))
    (hd : chartDistance V C (P₁.comp L.Φ) (P₂.comp L.Φ) < untiltNorm V (P₁ (C'.definingEquation p)) (P₁ Del) ^ 2) :
    IsNear V C' P₁ P₂ ∧
      chartDistance V C' P₁ P₂ * untiltNorm V (P₁ (C'.definingEquation p)) (P₁ Del) ≤ chartDistance V C (P₁.comp L.Φ) (P₂.comp L.Φ) := by
  classical
  obtain ⟨τ, J, J', E, h, h', hτ, hJ, hJ', hE0, hEt, hEs, hh, hh', hsub, hu⟩ := exists_formalExpansionMaps_of_isLift V C C' L P₁ τ₁ h₁
  obtain ⟨τ₂', -, -, -, -, -, hτ₂, -⟩ := exists_formalExpansionMaps_of_isLift V C C' L P₂ τ₂ h₂
  have hd₁ : IsDistinguished V (P₁ (C'.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' P₁ τ₁ h₁
  have hd₂ : IsDistinguished V (P₂ (C'.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' P₂ τ₂ h₂
  set ξ₂ := P₂ (C'.definingEquation p) with hξ₂
  set m := untiltNorm V (P₁ (C'.definingEquation p)) (P₁ Del) with hm
  have hm1 : m ≤ 1 := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₁).2.2.2.2.2.1 _
  have hm21 : m ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hm1
  have hjac : jacobianDet E = P₁ Del := hDel P₁ τ₁ J' E h₁ hJ' hE0 hEt
  have hcc : MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = P₁ L.v * P₁ (C'.definingEquation p) := by
    rw [← hh, hJ.1, RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
  have hJm : untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (jacobianDet E) = m := by
    rw [hcc, hjac, untiltNorm_congr V (span_singleton_isUnit_mul (L.v_unit.map P₁))]
  obtain ⟨ε, ψ, hψ, hspψ, hψc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V n S hAC C (P₁.comp L.Φ) (P₂.comp L.Φ) τ τ₂' J
    hτ hτ₂ hJ hsc (lt_of_lt_of_le hd hm21)
  have hΦFF : Ideal.span {(P₂.comp L.Φ) (C.definingEquation p)} = Ideal.span {ξ₂} := by
    rw [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul, span_singleton_isUnit_mul (L.v_unit.map P₂)]
  have hI : Ideal.span {ψ (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} = Ideal.span {ξ₂} := by
    rw [← hh, hspψ, hΦFF]
  have hψc' : ∀ s, (P₂.comp L.Φ) s - ψ (J s) ∈ Ideal.span {ξ₂} := fun s => hΦFF ▸ hψc s
  have hrad : ballRadius V ε = chartDistance V C (P₁.comp L.Φ) (P₂.comp L.Φ) := by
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
  have ht : ∀ i, (Q'.comp L.Φ) (C.coord i) - (P₂.comp L.Φ) (C.coord i) ∈ Ideal.span {ξ₂} := by
    intro i
    have e1 : (Q'.comp L.Φ) (C.coord i) = P₁ (L.Φ (C.coord i)) + P₁ (L.Φ (C.logFactor i)) * ψ' (E i) := by
      rw [RingHom.comp_apply, hQ'apply, hEt i, map_add, map_mul]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have e2 : ψ (J (C.coord i)) = P₁ (L.Φ (C.coord i)) + P₁ (L.Φ (C.logFactor i)) * WittVector.teichmuller p (ε i) := by
      rw [hJ.2 i, map_add, map_mul, hψ.2 i]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, RingHom.comp_apply]
    have h3 : (Q'.comp L.Φ) (C.coord i) - (P₂.comp L.Φ) (C.coord i) =
        P₁ (L.Φ (C.logFactor i)) * (ψ' (E i) - WittVector.teichmuller p (ε i)) -
          ((P₂.comp L.Φ) (C.coord i) - ψ (J (C.coord i))) := by
      rw [e1, e2]; ring
    rw [h3]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hE'' i)) (hψc' (C.coord i))
  have hs : ∀ s, untiltNorm V ξ₂ ((Q'.comp L.Φ) s - (P₂.comp L.Φ) s) ≤ max (ballRadius V ε') (ballRadius V ε) := by
    intro s
    have e : (Q'.comp L.Φ) s - (P₂.comp L.Φ) s =
        (ψ' (J' (L.Φ s)) - MvPowerSeries.constantCoeff (J' (L.Φ s))) -
        ((ψ (J s) - MvPowerSeries.constantCoeff (J s)) + ((P₂.comp L.Φ) s - ψ (J s))) := by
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
    (P₂.comp L.Φ) ht c hvc
    (fun s => (hle _ c).1 (by rw [hc]; exact le_trans (hs s) (le_max_left _ _)))
  have hfrac : ∀ (s' u : S') (s s₁ : S) (N M : ℕ) (w : S'),
      u * w - L.Φ (∏ l, C.coord l ^ C.α l) ^ M ∈ Ideal.span {C'.definingEquation p} →
      L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u - L.Φ s₁ ∈ Ideal.span {C'.definingEquation p} →
      L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u * s' - L.Φ s ∈ Ideal.span {C'.definingEquation p} →
      Q' s' - P₂ s' ∈ Ideal.span {ξ₂} := by
    intro s' u s s₁ N M w hw hN1 hN2
    set X := L.Φ (∏ l, C.coord l ^ C.α l) with hX
    have hQF : Q' (C'.definingEquation p) ∈ Ideal.span {ξ₂} := by
      rw [show Q' (C'.definingEquation p) = ψ' (J' (C'.definingEquation p)) from rfl, ← hQFF]
      exact Ideal.mem_span_singleton_self _
    have tQ : ∀ {x : S'}, x ∈ Ideal.span {C'.definingEquation p} → Q' x ∈ Ideal.span {ξ₂} := fun hx =>
      (Ideal.span_singleton_le_iff_mem _).2 hQF (map_mem_span_singleton Q' hx)
    have tP : ∀ {x : S'}, x ∈ Ideal.span {C'.definingEquation p} → P₂ x ∈ Ideal.span {ξ₂} := fun hx =>
      map_mem_span_singleton P₂ hx
    have a1 := tQ hN1
    have a2 := tQ hN2
    have b1 := tP hN1
    have b2 := tP hN2
    have bw := tP hw
    have c1 := hag s
    have c2 := hag s₁
    simp only [map_sub, map_mul, map_pow, RingHom.comp_apply] at a1 a2 b1 b2 c1 c2 bw
    have hX0 : untiltNorm V ξ₂ (P₂ X) ≠ 0 := by
      obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
      rw [hX, L.hπ, map_mul, hmul, hunit _ (L.wπ_unit.map P₂), mul_one]
      exact untiltNorm_monomial_ne_zero_of_isLift V h₂ hd₂
    have hu0 : untiltNorm V ξ₂ (P₂ u) ≠ 0 := by
      obtain ⟨-, hmul, -, -, -, -, hcongr, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
      have := hcongr _ _ bw
      rw [hmul, untiltNorm_pow V hd₂] at this
      exact left_ne_zero_of_mul (this ▸ pow_ne_zero M hX0)
    have key : Ideal.Quotient.mk (Ideal.span {ξ₂}) ((P₂ X ^ N * P₂ u) * (Q' s' - P₂ s')) = 0 := by
      have a1' := Ideal.Quotient.eq.2 a1
      have a2' := Ideal.Quotient.eq.2 a2
      have b1' := Ideal.Quotient.eq.2 b1
      have b2' := Ideal.Quotient.eq.2 b2
      have c1' := Ideal.Quotient.eq.2 c1
      have c2' := Ideal.Quotient.eq.2 c2
      simp only [map_sub, map_mul, map_pow] at a1' a2' b1' b2' c1' c2' ⊢
      linear_combination (Ideal.Quotient.mk (Ideal.span {ξ₂}) (Q' s')) * b1' - b2' -
        (Ideal.Quotient.mk (Ideal.span {ξ₂}) (Q' s')) * c2' -
        (Ideal.Quotient.mk (Ideal.span {ξ₂}) (Q' s')) * a1' + a2' + c1'
    refine mem_span_of_mul_mem_of_untiltNorm_ne_zero V hd₂ ?_ (Ideal.Quotient.eq_zero_iff_mem.1 key)
    obtain ⟨-, hmul, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
    rw [hmul, untiltNorm_pow V hd₂]
    exact mul_ne_zero (pow_ne_zero N hX0) hu0
  have hQP : ∀ s', Q' s' - P₂ s' ∈ Ideal.span {ξ₂} := by
    intro s'
    apply mem_span_of_untiltNorm_eq_zero V hd₂
    by_contra hne
    obtain ⟨K, hK⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) (max_lt h₁.2.2 h₂.2.2)
    obtain ⟨u, s, s₁, N, M, w, y, hw, hN1, hN2⟩ := hbir s' K
    have h0 := hfrac _ u s s₁ N M w hw hN1 hN2
    have e : Q' s' - P₂ s' = (Q' (s' - (∏ l, C'.coord l ^ C'.α l) ^ K * y) - P₂ (s' - (∏ l, C'.coord l ^ C'.α l) ^ K * y)) +
        (Q' ((∏ l, C'.coord l ^ C'.α l) ^ K * y) - P₂ ((∏ l, C'.coord l ^ C'.α l) ^ K * y)) := by
      simp only [map_sub]; ring
    obtain ⟨-, hmul, hadd, -, -, hle1, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
    have hb : untiltNorm V ξ₂ (Q' s' - P₂ s') ≤
        max (V.v (∏ l, τ₁ l ^ C'.α l)) (V.v (∏ l, τ₂ l ^ C'.α l)) ^ K := by
      rw [e]
      refine (hadd _ _).trans (max_le ?_ ?_)
      · rw [untiltNorm_eq_zero_of_mem_span V hd₂ h0]; positivity
      · refine (untiltNorm_sub_le V hd₂ _ _).trans (max_le ?_ ?_)
        · rw [map_mul, hmul, map_pow, untiltNorm_pow V hd₂, untiltNorm_monomial_of_isLift V hQ' hd₂]
          exact (mul_le_of_le_one_right (by positivity) (hle1 _)).trans
            (pow_le_pow_left₀ (by positivity) (le_max_left _ _) K)
        · rw [map_mul, hmul, map_pow, untiltNorm_pow V hd₂, untiltNorm_monomial_of_isLift V h₂ hd₂]
          exact (mul_le_of_le_one_right (by positivity) (hle1 _)).trans
            (pow_le_pow_left₀ (by positivity) (le_max_right _ _) K)
    exact absurd hb (not_le.2 hK)
  have hdist : chartDistance V C' P₁ P₂ = ballRadius V ε' := by
    rw [← hdQ']
    refine chartDistance_congr V _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' _ τ₁ hQ')
      (by rw [show Q' (C'.definingEquation p) = ψ' (J' (C'.definingEquation p)) from rfl, hQFF]) (fun s' => ?_)
    have := (Ideal.neg_mem_iff _).2 (hQP s')
    rw [neg_sub] at this
    rw [show Q' (C'.definingEquation p) = ψ' (J' (C'.definingEquation p)) from rfl, hQFF]
    exact this
  refine ⟨isNear_of_untiltNorm_sub_le V hd₂ hrε' (fun s' => ?_), ?_⟩
  · have e : P₂ s' - P₁ s' = -(Q' s' - P₂ s') + (ψ' (J' s') - MvPowerSeries.constantCoeff (J' s')) := by
      rw [hJ'.1, hQ'apply]; ring
    rw [e]
    obtain ⟨-, -, hadd, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
    refine le_trans (hadd _ _) (max_le ?_ (untiltNorm_sub_constantCoeff_le_ballRadius V hψ' hd₂ _))
    rw [untiltNorm_eq_zero_of_mem_span V hd₂ ((Ideal.neg_mem_iff _).2 (hQP s'))]; positivity
  · rw [hdist, ← hrad]; exact hrad'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance
