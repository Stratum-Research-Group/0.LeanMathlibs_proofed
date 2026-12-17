import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MovedPointsData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.untiltNorm_le_max_sub {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ x ≤ max (untiltNorm V ξ (x - y)) (untiltNorm V ξ y) := by
  have h := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.1 (x - y) y
  rwa [sub_add_cancel] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.untiltNorm_sub_comm {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x - y) = untiltNorm V ξ (y - x) := by
  rw [← neg_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_neg V hξ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.untiltNorm_teichmuller_sub_le_of_untiltNorm_le {η η' : WittVector p O} (hη : IsDistinguished V η) (hη' : IsDistinguished V η') {c d : O} {w w' : WittVector p O}
    (r : ℝ≥0) (hc : 0 < V.v c) (hd : V.v d ≤ V.v c)
    (h1 : untiltNorm V η' (WittVector.teichmuller p c * w - WittVector.teichmuller p d * w') ≤ r * V.v c)
    (h2 : untiltNorm V η' η ≤ r) :
    untiltNorm V η (WittVector.teichmuller p c * w - WittVector.teichmuller p d * w') ≤ r * V.v c := by
  obtain ⟨e, he⟩ := V.dvd_of_le d c hd
  have hx : WittVector.teichmuller p c * w - WittVector.teichmuller p d * w' =
      WittVector.teichmuller p c * (w - WittVector.teichmuller p e * w') := by
    rw [he, map_mul]; ring
  obtain ⟨hT, hM, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V η hη
  obtain ⟨hT', hM', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V η' hη'
  rw [hx, hM', hT'] at h1
  have hz : untiltNorm V η' (w - WittVector.teichmuller p e * w') ≤ r := by
    rw [mul_comm r] at h1
    exact le_of_mul_le_mul_left h1 hc
  have hz2 : untiltNorm V η (w - WittVector.teichmuller p e * w') ≤ r :=
    ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V η η' hη hη').2 _).trans (max_le hz h2)
  rw [hx, hM, hT, mul_comm r]
  exact mul_le_mul_of_nonneg_left hz2 zero_le

variable {n : ℕ} {S : Type w} [CommRing S] {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.exists_isUnit_map_var_eq_teichmuller_mul {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {l : ℕ} (B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C) (hB : IsMonomialBaseLift B)
    {j : S →+* WittVector p O} {τ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (a : Fin l) :
    ∃ w : WittVector p O, IsUnit w ∧ j (B.v a) = WittVector.teichmuller p (∏ i, τ i ^ B.av a i) * w := by
  have hi : ∀ i, ∃ w : WittVector p O, IsUnit w ∧
      j (C.coord i) ^ B.av a i = WittVector.teichmuller p (τ i ^ B.av a i) * w := by
    intro i
    by_cases h : i ∈ C.xs
    · obtain ⟨w, hw, e⟩ := hj.1 i h
      exact ⟨w ^ B.av a i, hw.pow _, by rw [e, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by rw [hB a i h]; simp⟩
  choose W hW hE using hi
  refine ⟨(∏ i, W i) * j (B.uv a), (IsUnit.mul ?_ ((B.uv_unit a).map j)), ?_⟩
  · rw [show (∏ i, W i) = ((∏ i, (hW i).unit : (WittVector p O)ˣ) : WittVector p O) by simp [Units.coe_prod]]
    exact Units.isUnit _
  · rw [B.hv a, map_mul, map_prod, map_prod]
    simp only [map_pow, hE, Finset.prod_mul_distrib]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.valuation_prod_pow_exponent_pos {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {l : ℕ} (B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C) (hB : IsMonomialBaseLift B)
    {j : S →+* WittVector p O} {τ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (a : Fin l) :
    0 < V.v (∏ i, τ i ^ B.av a i) := by
  rw [map_prod]
  refine Finset.prod_pos fun i _ => ?_
  rw [map_pow]
  by_cases h : i ∈ C.xs
  · exact pow_pos (pos_iff_ne_zero.2 fun h0 => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.logCoord_ne_zero_of_isLift V C hj h (V.eq_zero _ h0)) _
  · rw [hB a i h, pow_zero]; exact one_pos

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.untiltNorm_definingEquation_le_max {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O} {τ τ' : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j' τ')
    {η : WittVector p O} (hη : IsDistinguished V η) (h0 : untiltNorm V η (j' (C.definingEquation p)) = 0) :
    untiltNorm V η (j (C.definingEquation p)) ≤ max (V.v (∏ i, τ i ^ C.α i)) (V.v (∏ i, τ' i ^ C.α i)) := by
  obtain ⟨-, hM, hadd, -, -, hle1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V η hη
  have e : j (C.definingEquation p) - j' (C.definingEquation p) = j' (∏ i, C.coord i ^ C.α i) * j' C.g - j (∏ i, C.coord i ^ C.α i) * j C.g := by
    simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast]; ring
  have h1 := untiltNorm_le_max_sub V hη (j (C.definingEquation p)) (j' (C.definingEquation p))
  rw [h0, e] at h1
  refine h1.trans (max_le ?_ zero_le)
  rw [sub_eq_add_neg]
  refine (hadd _ _).trans (max_le ?_ ?_)
  · rw [hM, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_boundaryMonomial_eq_valuation V C hj' hη]
    exact (mul_le_of_le_one_right zero_le (hle1 _)).trans (le_max_right _ _)
  · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_neg V hη, hM, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_boundaryMonomial_eq_valuation V C hj hη]
    exact (mul_le_of_le_one_right zero_le (hle1 _)).trans (le_max_left _ _)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.span_definingEquation_eq_span_untiltGenerator {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {ι : K →ₐ[k] K'} {Q : UntiltPoint Vp k K' t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ) :
    Ideal.span {j (c.C.definingEquation p)} = Ideal.span {Q.ξ} :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.span_toRingHom_definingEquation_eq_span_untiltGenerator {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {nB : ℕ} {SB : Type w'} [CommRing SB]
    (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p CB c.C) {ι : K →ₐ[k] K'} {Q : UntiltPoint Vp k K' t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ) :
    Ideal.span {j (L.Φ (CB.definingEquation p))} = Ideal.span {Q.ξ} := by
  rw [L.map_equation_eq_unit_mul, map_mul, Ideal.span_singleton_mul_left_unit (L.v_unit.map j), span_definingEquation_eq_span_untiltGenerator c hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.sub_mem_span_untiltGenerator_of_isChartLift {π₁ π₂ : IdealSheaf k K} {U₁ U₂ : PointSpace k K} (c₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π₁ U₁) (c₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π₂ U₂) {ι : K →ₐ[k] K'}
    {Q : UntiltPoint Vp k K' t} {j₁ : c₁.S →+* WittVector p O} {j₂ : c₂.S →+* WittVector p O} {τ₁ : Fin c₁.n → O}
    {τ₂ : Fin c₂.n → O} (h₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c₁ ι Q j₁ τ₁) (h₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c₂ ι Q j₂ τ₂) (s₁ : c₁.S) (s₂ : c₂.S)
    (x : K) (hs₁ : ∃ a : c₁.A, (a : K) = x ∧ c₁.fch.ι a = Ideal.Quotient.mk _ s₁)
    (hs₂ : ∃ a : c₂.A, (a : K) = x ∧ c₂.fch.ι a = Ideal.Quotient.mk _ s₂) : j₁ s₁ - j₂ s₂ ∈ Ideal.span {Q.ξ} := by
  have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp Q.ξ Q.dist).2.1
  have hinj := IsFractionRing.injective (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)
  obtain ⟨a₁, ha₁, hι₁⟩ := hs₁
  obtain ⟨a₂, ha₂, hι₂⟩ := hs₂
  obtain ⟨g₁, e₁⟩ := h₁.2.2 a₁ s₁ hι₁.symm
  obtain ⟨g₂, e₂⟩ := h₂.2.2 a₂ s₂ hι₂.symm
  have hx : (⟨ι (a₁ : K), g₁⟩ : Q.R) = ⟨ι (a₂ : K), g₂⟩ := Subtype.ext (by simp only [ha₁, ha₂])
  exact Ideal.Quotient.eq.mp (hinj (by rw [e₁, e₂, hx]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.untiltNorm_le_max_of_isChartLift {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {ι : K →ₐ[k] K'} {Q Q₂ : UntiltPoint Vp k K' t}
    {j j₂ : c.S →+* WittVector p O} {τ τ₂ : Fin c.n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ) (hj₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q₂ j₂ τ₂) :
    untiltNorm Vp Q.ξ Q₂.ξ ≤ max (Vp.v (∏ i, τ₂ i ^ c.C.α i)) (Vp.v (∏ i, τ i ^ c.C.α i)) := by
  obtain ⟨-, hM, -, -, h0, hle1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp Q.ξ Q.dist
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp
    (show Q₂.ξ ∈ Ideal.span {j₂ (c.C.definingEquation p)} by rw [span_definingEquation_eq_span_untiltGenerator c hj₂]; exact Ideal.mem_span_singleton_self _)
  have hz : untiltNorm Vp Q.ξ (j (c.C.definingEquation p)) = 0 :=
    (h0 _).2 (by rw [← span_definingEquation_eq_span_untiltGenerator c hj]; exact Ideal.mem_span_singleton_self _)
  rw [← hm, hM]
  exact (mul_le_of_le_one_left zero_le (hle1 _)).trans (untiltNorm_definingEquation_le_max Vp hj₂.2.1 hj.2.1 Q.dist hz)

end


section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness.varNormCloseOfMovedLift_of_idealNormEq (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (hPi : MovedPointLifts.IdealNormEqOfSimilarToMove Vp) (hU : MovedPointLifts.IdealNormEqLiftMonomialNorm Vp F₀ N X' V) :
    MovedPointLifts.VarNormCloseOfMovedLift Vp F₀ N X' V := by
  intro hPr q j' τ' hj' a
  obtain ⟨hN, -, -, -, hAC, hStd⟩ := hPr
  have hP := q.P.dist
  have hQ1 := q.Q₁.dist
  have hQ2 := q.Q₂.dist
  have hDQ₁ : IsDistinguished Vp (q.jQ₁ (q.D₁.c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ _ _ _ q.hjQ₁.2.1
  have hDQ₂ : IsDistinguished Vp (q.jQ₂ (q.D₂.c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ _ _ _ q.hjQ₂.2.1
  have e1 : Vp.v (∏ i, q.τQ₁ i ^ q.D₁.c.C.α i) = Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) :=
    hPi hAC q.D₁.c.C q.D₁.cB.C q.D₁.B.L N q.j₁ q.jQ₁ q.τ₁ q.τQ₁ q.β₁ q.jb₁ _ _ hN q.hj₁.2.1 q.hjQ₁.2.1 q.hm₁ q.hd₁
      hDQ₁ q.hs₁
  have e2 : Vp.v (∏ i, q.τQ₂ i ^ q.D₂.c.C.α i) = Vp.v (∏ i, q.τ₂ i ^ q.D₂.c.C.α i) :=
    hPi hAC q.D₂.c.C q.D₂.cB.C q.D₂.B.L N q.j₂ q.jQ₂ q.τ₂ q.τQ₂ q.β₂ q.jb₂ _ _ hN q.hj₂.2.1 q.hjQ₂.2.1 q.hm₂ q.hd₂
      hDQ₂ q.hs₂
  have e3 : Vp.v (∏ i, q.τ₂ i ^ q.D₂.c.C.α i) = Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) := by
    have h1 := hU hStd q.D₁.c q.P q.j₁ q.τ₁ q.hP q.hj₁
    have h2 := hU hStd q.D₂.c q.P q.j₂ q.τ₂ q.hP q.hj₂
    exact NNReal.coe_injective (h2.symm.trans h1)
  have e4 : Vp.v (∏ i, τ' i ^ q.D₁.c.C.α i) = Vp.v (∏ i, q.τQ₂ i ^ q.D₂.c.C.α i) := by
    have h1 := hU hStd q.D₁.c q.Q₂ j' τ' q.hQ₂ hj'
    have h2 := hU hStd q.D₂.c q.Q₂ q.jQ₂ q.τQ₂ q.hQ₂ q.hjQ₂
    exact NNReal.coe_injective (h1.symm.trans h2)
  set π := Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) with hπ
  have hπ1 : π < 1 := q.hj₁.2.1.2.2
  have hδP : untiltNorm Vp q.P.ξ q.Q₂.ξ ≤ π := by
    have := untiltNorm_le_max_of_isChartLift q.D₁.c q.hj₁ hj'
    rwa [e4, e2, e3, max_self] at this
  have hδQ : untiltNorm Vp q.Q₁.ξ q.Q₂.ξ ≤ π := by
    have := untiltNorm_le_max_of_isChartLift q.D₁.c q.hjQ₁ hj'
    rwa [e4, e2, e3, e1, max_self] at this
  obtain ⟨w₀, hw₀, ex₀⟩ := exists_isUnit_map_var_eq_teichmuller_mul Vp q.D₁.B q.D₁.mono q.hjQ₁.2.1 a
  obtain ⟨w₁, hw₁, ex₁⟩ := exists_isUnit_map_var_eq_teichmuller_mul Vp q.D₁.B q.D₁.mono q.hj₁.2.1 a
  obtain ⟨w₂, hw₂, ex₂⟩ := exists_isUnit_map_var_eq_teichmuller_mul Vp q.D₂.B q.D₂.mono q.hj₂.2.1 a
  set c₀ := ∏ i, q.τQ₁ i ^ q.D₁.B.av a i with hc₀d
  set c₁ := ∏ i, q.τ₁ i ^ q.D₁.B.av a i with hc₁d
  set c₂ := ∏ i, q.τ₂ i ^ q.D₂.B.av a i with hc₂d
  have hc₁ : 0 < Vp.v c₁ := valuation_prod_pow_exponent_pos Vp q.D₁.B q.D₁.mono q.hj₁.2.1 a
  obtain ⟨hTQ, hMulQ, haddQ, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp q.Q₁.ξ hQ1
  have hcQ1 : untiltNorm Vp ((q.jQ₁.comp q.D₁.B.L.Φ) (q.D₁.cB.C.definingEquation p)) = untiltNorm Vp q.Q₁.ξ :=
    funext (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (span_toRingHom_definingEquation_eq_span_untiltGenerator q.D₁.c q.D₁.cB.C q.D₁.B.L q.hjQ₁))
  have hs1 := q.hs₁.2.2 a
  simp only [hcQ1] at hs1
  rw [ex₀, ex₁, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hQ1 _ hw₁] at hs1
  have hπc : π * Vp.v c₁ < Vp.v c₁ := mul_lt_of_lt_one_left hc₁ hπ1
  have hle0 : Vp.v c₀ ≤ Vp.v c₁ := by
    have := untiltNorm_le_max_sub Vp hQ1 (WittVector.teichmuller p c₀ * w₀) (WittVector.teichmuller p c₁ * w₁)
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hQ1 _ hw₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hQ1 _ hw₁] at this
    exact this.trans (max_le (hs1.trans hπc.le) le_rfl)
  have hle1 : Vp.v c₁ ≤ Vp.v c₀ := by
    have := untiltNorm_le_max_sub Vp hQ1 (WittVector.teichmuller p c₁ * w₁) (WittVector.teichmuller p c₀ * w₀)
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hQ1 _ hw₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hQ1 _ hw₁,
      untiltNorm_sub_comm Vp hQ1] at this
    rcases le_max_iff.1 this with h | h
    · exact absurd (h.trans hs1) (not_le.2 hπc)
    · exact h
  obtain ⟨-, -, -, -, h0P, -, hcgP, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp q.P.ξ hP
  have hv21 := sub_mem_span_untiltGenerator_of_isChartLift q.D₂.c q.D₁.c q.hj₂ q.hj₁ (q.D₂.B.v a) (q.D₁.B.v a) _ (q.D₂.hv a) (q.D₁.hv a)
  rw [ex₂, ex₁] at hv21
  have hc21 : Vp.v c₂ = Vp.v c₁ := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hP _ hw₂, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hP _ hw₁]
    exact hcgP _ _ hv21
  have hP0 : untiltNorm Vp q.P.ξ (WittVector.teichmuller p c₁ * w₁ - WittVector.teichmuller p c₂ * w₂) = 0 :=
    (h0P _).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hv21)
  obtain ⟨-, -, hadd2, -, -, -, hcg2, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp q.Q₂.ξ hQ2
  have hc' : untiltNorm Vp (j' (q.D₁.B.L.Φ (q.D₁.cB.C.definingEquation p))) = untiltNorm Vp q.Q₂.ξ :=
    funext (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (span_toRingHom_definingEquation_eq_span_untiltGenerator q.D₁.c q.D₁.cB.C q.D₁.B.L hj'))
  have hcQ2 : untiltNorm Vp ((q.jQ₂.comp q.D₂.B.L.Φ) (q.D₂.cB.C.definingEquation p)) = untiltNorm Vp q.Q₂.ξ :=
    funext (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (span_toRingHom_definingEquation_eq_span_untiltGenerator q.D₂.c q.D₂.cB.C q.D₂.B.L q.hjQ₂))
  have hs2 := q.hs₂.2.2 a
  simp only [hcQ2] at hs2
  rw [ex₂, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hQ2 _ hw₂, e3, hc21] at hs2
  have hT3 := untiltNorm_teichmuller_sub_le_of_untiltNorm_le Vp hQ2 hP π hc₁ hc21.le (by rw [hP0]; exact zero_le) hδP
  have hT4 := untiltNorm_teichmuller_sub_le_of_untiltNorm_le Vp hQ2 hQ1 π hc₁ hle0 (by rw [untiltNorm_sub_comm Vp hQ1]; exact hs1) hδQ
  have hv' := sub_mem_span_untiltGenerator_of_isChartLift q.D₁.c q.D₂.c hj' q.hjQ₂ (q.D₁.B.v a) (q.D₂.B.v a) _ (q.D₁.hv a) (q.D₂.hv a)
  simp only [hc']
  rw [ex₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit Vp hQ2 _ hw₀, e1, le_antisymm hle0 hle1]
  have e5 : untiltNorm Vp q.Q₂.ξ (j' (q.D₁.B.v a) - WittVector.teichmuller p c₀ * w₀) =
      untiltNorm Vp q.Q₂.ξ (q.jQ₂ (q.D₂.B.v a) - WittVector.teichmuller p c₀ * w₀) :=
    hcg2 _ _ (by rw [sub_sub_sub_cancel_right]; exact hv')
  rw [e5]
  have e6 : q.jQ₂ (q.D₂.B.v a) - WittVector.teichmuller p c₀ * w₀ =
      (q.jQ₂ (q.D₂.B.v a) - WittVector.teichmuller p c₂ * w₂) +
        (-(WittVector.teichmuller p c₁ * w₁ - WittVector.teichmuller p c₂ * w₂) +
          (WittVector.teichmuller p c₁ * w₁ - WittVector.teichmuller p c₀ * w₀)) := by ring
  rw [e6]
  refine (hadd2 _ _).trans (max_le hs2 ((hadd2 _ _).trans (max_le ?_ hT4)))
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_neg Vp hQ2]
  exact hT3

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.VariableNormCloseness
