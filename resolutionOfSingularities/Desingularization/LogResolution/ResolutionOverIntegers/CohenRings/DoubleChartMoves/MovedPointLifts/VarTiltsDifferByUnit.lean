import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MovedPointsData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveLiftValuations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
namespace ChartLiftTilt

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.exists_eq_mul_valuation_eq_one_of_untiltNorm_sub_lt (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {q r : O} {w₁ w₂ : WittVector p O}
    (hq : V.v q ≠ 0) (hw₁ : IsUnit w₁) (hw₂ : IsUnit w₂)
    (hlt : untiltNorm V ξ (WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁) < V.v q) :
    ∃ e : O, r = q * e ∧ V.v e = 1 ∧ V.v (e * w₂.coeff 0 - w₁.coeff 0) < 1 := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hq1 : untiltNorm V ξ (WittVector.teichmuller p q * w₁) = V.v q := by
    rw [hmul, hTm, hunit _ hw₁, mul_one]
  have hq0 : 0 < V.v q := pos_iff_ne_zero.2 hq
  have hlt' : untiltNorm V ξ (WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁) <
      untiltNorm V ξ (WittVector.teichmuller p q * w₁) := by
    rw [hq1]; exact hlt
  have hrq : V.v r = V.v q := by
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.untiltNorm_eq_of_sub_lt V hξ hlt'
    rwa [hmul, hTm, hunit _ hw₂, mul_one, hq1] at this
  obtain ⟨e, he⟩ := V.dvd_of_le r q hrq.le
  have hve : V.v e = 1 := by
    rw [he, map_mul] at hrq
    exact (mul_eq_left₀ hq).1 hrq
  have hdiff : WittVector.teichmuller p r * w₂ - WittVector.teichmuller p q * w₁ =
      WittVector.teichmuller p q * (WittVector.teichmuller p e * w₂ - w₁) := by
    rw [he, map_mul]; ring
  have hsmall : untiltNorm V ξ (WittVector.teichmuller p e * w₂ - w₁) < 1 := by
    have h := hlt
    rw [hdiff, hmul, hTm] at h
    exact (mul_lt_iff_lt_one_right hq0).1 h
  have hc1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.OpenBallLeadingTerms.v_coeff_zero_lt_one_of_untiltNorm_lt_one V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ _ hsmall
  have ecoef : (WittVector.teichmuller p e * w₂ - w₁).coeff 0 = e * w₂.coeff 0 - w₁.coeff 0 := by
    change WittVector.constantCoeff (WittVector.teichmuller p e * w₂ - w₁) = _
    rw [map_sub, map_mul]
    show (WittVector.teichmuller p e).coeff 0 * w₂.coeff 0 - w₁.coeff 0 = _
    rw [WittVector.teichmuller_coeff_zero]
  rw [ecoef] at hc1
  exact ⟨e, he, hve, hc1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.untiltNorm_lt_valuation_of_le_mul (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {q : O} {w₁ x : WittVector p O}
    (hq : V.v q ≠ 0) (hw₁ : IsUnit w₁) {π : ℝ≥0} (hπ : π < 1)
    (hs : untiltNorm V ξ x ≤ π * untiltNorm V ξ (WittVector.teichmuller p q * w₁)) :
    untiltNorm V ξ x < V.v q := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  rw [hmul, hTm, hunit _ hw₁, mul_one] at hs
  exact lt_of_le_of_lt hs (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hq) hπ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.valuation_prod_pow_exponent_ne_zero (V : PerfectCompleteValuation p O) {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C} (hB : IsMonomialBaseLift B) {j : S →+* WittVector p O}
    {τ : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (a : Fin l) : V.v (∏ i, τ i ^ B.av a i) ≠ 0 := by
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [map_pow]
  by_cases hi : i ∈ C.xs
  · refine pow_ne_zero _ fun h => hL.2.1 (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [V.eq_zero _ h]; exact zero_pow (by have := C.α_pos i hi; omega)
  · rw [hB a i hi, pow_zero]; exact one_ne_zero

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {V : PerfectCompleteValuation p O}
  {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.isTiltAt_of_isChartLift {π : IdealSheaf k K'} {U : PointSpace k K'} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {Q : UntiltPoint V k K' t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') Q j τ) (s : c.S) {x : K'}
    (hx : ∃ a : c.A, (a : K') = x ∧ c.fch.ι a = Ideal.Quotient.mk _ s) {b : O}
    (hb : j s - WittVector.teichmuller p b ∈ Ideal.span {Q.ξ}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt Q x b := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨h, he⟩ := hL.2.2 a s ha.symm
  exact ⟨h, he.symm.trans (congrArg _ (Ideal.Quotient.eq.2 hb))⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.sub_mem_span_untiltGenerator_of_isChartLift {π : IdealSheaf k K'} {U : PointSpace k K'} (c₁ c₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {P : UntiltPoint V k K' t}
    {j₁ : c₁.S →+* WittVector p O} {τ₁ : Fin c₁.n → O} {j₂ : c₂.S →+* WittVector p O} {τ₂ : Fin c₂.n → O}
    (hL₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c₁ (AlgHom.id k K') P j₁ τ₁) (hL₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c₂ (AlgHom.id k K') P j₂ τ₂) (s₁ : c₁.S)
    (s₂ : c₂.S) {x : K'} (hx₁ : ∃ a : c₁.A, (a : K') = x ∧ c₁.fch.ι a = Ideal.Quotient.mk _ s₁)
    (hx₂ : ∃ a : c₂.A, (a : K') = x ∧ c₂.fch.ι a = Ideal.Quotient.mk _ s₂) :
    j₂ s₂ - j₁ s₁ ∈ Ideal.span {P.ξ} := by
  obtain ⟨a₁, ha₁, hι₁⟩ := hx₁
  obtain ⟨a₂, ha₂, hι₂⟩ := hx₂
  have h := ha₁.trans ha₂.symm
  obtain ⟨h1, e1⟩ := hL₁.2.2 a₁ s₁ hι₁.symm
  obtain ⟨h2, e2⟩ := hL₂.2.2 a₂ s₂ hι₂.symm
  have e : P.η ⟨_, h2⟩ = P.η ⟨_, h1⟩ := congrArg P.η (Subtype.ext h.symm)
  rw [← e1, ← e2] at e
  have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V P.ξ P.dist).2.1
  exact Ideal.Quotient.eq.1 (IsFractionRing.injective _ _ e)
end

end ChartLiftTilt

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.varTiltsDifferByOneUnit {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {mt : ℕ} {t : Fin mt → k} (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') : MovedPointLifts.VarTiltsDifferByOneUnit Vp F₀ N X' V := by
  intro hpre q a
  obtain ⟨-, -, -, -, hAC, -⟩ := hpre
  obtain ⟨U₁, hU₁, eU₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.exists_isUnit_var_eq_teichmuller_mul Vp q.D₁.mono q.hj₁.2.1 a
  obtain ⟨W₁, hW₁, eW₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.exists_isUnit_var_eq_teichmuller_mul Vp q.D₁.mono q.hjQ₁.2.1 a
  obtain ⟨U₂, hU₂, eU₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.exists_isUnit_var_eq_teichmuller_mul Vp q.D₂.mono q.hj₂.2.1 a
  obtain ⟨W₂, hW₂, eW₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.exists_isUnit_var_eq_teichmuller_mul Vp q.D₂.mono q.hjQ₂.2.1 a
  have hS₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.valuation_prod_pow_exponent_ne_zero Vp q.D₁.mono q.hj₁.2.1 a
  have hS₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.valuation_prod_pow_exponent_ne_zero Vp q.D₂.mono q.hj₂.2.1 a
  have hξ₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ q.D₁.cB.C _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry.isLift_comp_logLift Vp q.D₁.B.L q.hjQ₁.2.1)
  have hξ₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ q.D₂.cB.C _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry.isLift_comp_logLift Vp q.D₂.B.L q.hjQ₂.2.1)
  have hs₁ := q.hs₁.2.2 a
  have hs₂ := q.hs₂.2.2 a
  simp only [RingHom.comp_apply] at hξ₁ hξ₂ hs₁ hs₂
  rw [eU₁, eW₁] at hs₁
  rw [eU₂, eW₂] at hs₂
  obtain ⟨e₁, he₁, hve₁, hc₁⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.exists_eq_mul_valuation_eq_one_of_untiltNorm_sub_lt Vp hξ₁ hS₁ hU₁ hW₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.untiltNorm_lt_valuation_of_le_mul Vp hξ₁ hS₁ hU₁ q.hj₁.2.1.2.2 hs₁)
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.sub_mem_span_untiltGenerator_of_isChartLift q.D₁.c q.D₂.c q.hj₁ q.hj₂ (q.D₁.B.v a) (q.D₂.B.v a)
    (q.D₁.hv a) (q.D₂.hv a)
  rw [eU₁, eU₂] at hP
  have hP0 : untiltNorm Vp q.P.ξ (WittVector.teichmuller p (∏ i, q.τ₂ i ^ q.D₂.B.av a i) * U₂ -
      WittVector.teichmuller p (∏ i, q.τ₁ i ^ q.D₁.B.av a i) * U₁) < Vp.v (∏ i, q.τ₁ i ^ q.D₁.B.av a i) := by
    rw [((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ q.P.dist).2.2.2.2.1 _).2 hP]
    exact pos_iff_ne_zero.2 hS₁
  obtain ⟨e₂, he₂, hve₂, hc₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.exists_eq_mul_valuation_eq_one_of_untiltNorm_sub_lt Vp q.P.dist hS₁ hU₁ hU₂ hP0
  obtain ⟨e₃, he₃, hve₃, hc₃⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.exists_eq_mul_valuation_eq_one_of_untiltNorm_sub_lt Vp hξ₂ hS₂ hU₂ hW₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.untiltNorm_lt_valuation_of_le_mul Vp hξ₂ hS₂ hU₂ q.hj₂.2.1.2.2 hs₂)
  have hSO := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.sharpSurjectiveOfAlgClosed Vp hAC
  obtain ⟨x₁, hx₁⟩ := hSO q.Q₁.ξ q.Q₁.dist W₁
  obtain ⟨x₂, hx₂⟩ := hSO q.Q₂.ξ q.Q₂.dist W₂
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_coeff_zero_sub_lt_one_of_sub_mem_span Vp q.Q₁.dist hx₁
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_coeff_zero_sub_lt_one_of_sub_mem_span Vp q.Q₂.dist hx₂
  have hw10 : Vp.v (W₁.coeff 0) = 1 :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.v_eq_one_of_isUnit Vp (hW₁.map (WittVector.constantCoeff : WittVector p O →+* O))
  have hvx₁ : Vp.v x₁ = 1 := by
    rw [← hw10]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap, hw10]; exact h1
  have hex : Vp.v (e₁ * x₁) = 1 := by rw [map_mul, hve₁, hvx₁, one_mul]
  obtain ⟨d, hd⟩ := Vp.dvd_of_le 1 (e₁ * x₁) (by rw [hex, map_one])
  have hvd : Vp.v d = 1 := by
    have := congrArg Vp.v hd
    rw [map_one, map_mul, hex, one_mul] at this
    exact this.symm
  refine ⟨(∏ i, q.τQ₁ i ^ q.D₁.B.av a i) * x₁, e₂ * e₃ * x₂ * d, ?_, ?_, ?_⟩
  · refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.isTiltAt_of_isChartLift q.D₁.c q.hjQ₁ (q.D₁.B.v a) (q.D₁.hv a) ?_
    rw [eW₁, map_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hx₁
  · have e : (∏ i, q.τQ₁ i ^ q.D₁.B.av a i) * x₁ * (e₂ * e₃ * x₂ * d) =
        (∏ i, q.τQ₂ i ^ q.D₂.B.av a i) * x₂ := by
      rw [he₃, he₂, he₁]
      linear_combination (-((∏ i, q.τ₁ i ^ q.D₁.B.av a i) * e₂ * e₃ * x₂)) * hd
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartLiftTilt.isTiltAt_of_isChartLift q.D₂.c q.hjQ₂ (q.D₂.B.v a) (q.D₂.hv a) ?_
    rw [e, eW₂, map_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hx₂
  · have ec : e₂ * e₃ * x₂ * d - 1 = (-(e₂ * e₃) * (W₂.coeff 0 - x₂) + e₂ * (e₃ * W₂.coeff 0 - U₂.coeff 0) +
        (e₂ * U₂.coeff 0 - U₁.coeff 0) + -(e₁ * W₁.coeff 0 - U₁.coeff 0) + e₁ * (W₁.coeff 0 - x₁)) * d := by
      linear_combination (-1 : O) * hd
    rw [ec, map_mul, hvd, mul_one]
    have hm : ∀ x y : O, Vp.v y < 1 → Vp.v (x * y) < 1 := fun x y hy => by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (Vp.le_one x)) hy
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (hm _ _ h2) (hm _ _ hc₃)) hc₂) (by rw [Valuation.map_neg]; exact hc₁)) (hm _ _ h1)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
