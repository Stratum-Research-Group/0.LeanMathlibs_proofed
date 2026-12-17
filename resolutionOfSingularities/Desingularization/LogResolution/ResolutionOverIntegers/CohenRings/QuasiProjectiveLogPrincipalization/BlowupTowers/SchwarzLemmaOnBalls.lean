import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusTowerHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaLinearTerm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.SchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {jF : ℕ} (F : EquivariantBoundaryVariety Λ K jF)

theorem supIdealNormOnBall_nonneg {W A : PointSpace Λ K} {g : IdealSheaf Λ K} {P : UntiltPoint Vp Λ K t} {r : ℝ} {b : Bool} :
    0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F W A g P r b := by
  apply Real.sSup_nonneg
  rintro x ⟨Q, -, rfl⟩
  exact untiltIdealNorm_nonneg A g Q

theorem exists_untiltPoint_inBall_of_isOpenUnitBallPoint (hCy : UntiltFieldIsValued Vp) {V : PointSpace Λ K} {c : ZariskiChart p (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V} {P : UntiltPoint Vp Λ K t}
    {jj : c.S →+* WittVector p O} {τ : Fin c.n → O} {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)}
    (hL : IsChartLift c (AlgHom.id Λ K) P jj τ) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jj J) {ε : Fin c.n → O}
    {ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hb : IsOpenUnitBallPoint Vp ε ψ) {r : ℝ}
    (hr : (ballRadius Vp ε : ℝ) < r) :
    ∃ Q : UntiltPoint Vp Λ K t, (∃ jQ τQ, IsChartLift c (AlgHom.id Λ K) Q jQ τQ) ∧
      InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true ∧
      ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
        Q.seminorm (a : K) = untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s)) := by
  obtain ⟨hL₂', hrad⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C jj τ J ε ψ hL.2.1 hGG hb
  have hd₂ : IsDistinguished Vp ((ψ.toRingHom.comp J) (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C _ τ hL₂'
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear Vp c.n c.S c.C jj J ε ψ hGG hb
  have hSameCenter := hasSameCenter_of_near hN hd₂
  obtain ⟨Q, -, hLQ, -, hv, -⟩ := exists_untiltPoint_isChartLift_of_lift hCy c hL₂' hd₂ (untiltFieldNorm_residueOfChart_lt_one_of_hasSameCenter hCy hL hSameCenter hd₂)
  refine ⟨Q, ⟨_, _, hLQ⟩, ⟨c, jj, _, τ, τ, hL, hLQ, hN, ?_⟩, fun a s hs => hv a s hs⟩
  simp only [if_true]
  rw [hrad]
  exact Real.lt_toNNReal_iff_coe_lt.2 hr

theorem untiltNorm_le_supIdealNormOnBall (hCy : UntiltFieldIsValued Vp) {V ballCenter : PointSpace Λ K} {g : IdealSheaf Λ K} (ha1 : ∀ Q : UntiltPoint Vp Λ K t, untiltIdealNorm ballCenter g Q ≤ 1)
    {c : ZariskiChart p (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V} {P : UntiltPoint Vp Λ K t} {jj : c.S →+* WittVector p O} {τ : Fin c.n → O}
    {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} (hL : IsChartLift c (AlgHom.id Λ K) P jj τ)
    (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jj J) {a : c.A} {s : c.S} (hs : Ideal.Quotient.mk _ s = c.fch.ι a)
    (hgen : ∀ (Q : UntiltPoint Vp Λ K t) jQ τQ, IsChartLift c (AlgHom.id Λ K) Q jQ τQ → Q.seminorm (a : K) ≤ untiltIdealNorm ballCenter g Q)
    {ε : Fin c.n → O} {ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hb : IsOpenUnitBallPoint Vp ε ψ) {r : ℝ} (hr : (ballRadius Vp ε : ℝ) < r) :
    (untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s)) : ℝ) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F V ballCenter g P r true := by
  obtain ⟨Q, ⟨jQ, τQ, hLQ⟩, hB, hv⟩ := exists_untiltPoint_inBall_of_isOpenUnitBallPoint F hCy hL hGG hb hr
  rw [← hv a s hs]
  refine (hgen Q jQ τQ hLQ).trans (le_csSup ⟨1, ?_⟩ ⟨Q, hB, rfl⟩)
  rintro x ⟨Q', -, rfl⟩
  exact ha1 Q'

theorem exists_eq_mul_definingEquation_of_untiltNorm_eq_zero {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {jj : S →+* WittVector p O}
    (hd : IsDistinguished Vp (jj (C.definingEquation p))) {s : S} (h0 : untiltNorm Vp (jj (C.definingEquation p)) (jj s) = 0) :
    ∃ a : WittVector p O, jj s = a * jj (C.definingEquation p) := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.1 _).1 h0)
  exact ⟨a, ha.symm⟩

theorem constantCoeff_sub_mul_definingEquation_eq_zero {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {jj : S →+* WittVector p O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C jj J) {s : S}
    {a : WittVector p O} (ha : jj s = a * jj (C.definingEquation p)) :
    MvPowerSeries.constantCoeff (J s - algebraMap (WittVector p O) _ a * J (C.definingEquation p)) = 0 := by
  rw [map_sub, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.constantCoeff_algebraMap, hGG.1, hGG.1, ha, sub_self]

theorem untiltNorm_sub_mul_definingEquation {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (s : S) (a : WittVector p O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hd : IsDistinguished Vp (ψ (J (C.definingEquation p)))) :
    untiltNorm Vp (ψ (J (C.definingEquation p))) (ψ (J s - algebraMap (WittVector p O) _ a * J (C.definingEquation p))) =
      untiltNorm Vp (ψ (J (C.definingEquation p))) (ψ (J s)) := by
  apply (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.2.2.1
  have e : ψ (J s - algebraMap (WittVector p O) _ a * J (C.definingEquation p)) - ψ (J s) = (-a) * ψ (J (C.definingEquation p)) := by
    rw [map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring
  rw [e]
  exact Ideal.mem_span_singleton'.2 ⟨-a, rfl⟩

theorem isDistinguished_definingEquation_of_isOpenUnitBallPoint {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {jj : S →+* WittVector p O}
    {τ : Fin n → O} {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hL : IsLift Vp C jj τ)
    (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C jj J) {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hb : IsOpenUnitBallPoint Vp ε ψ) :
    IsDistinguished Vp (ψ (J (C.definingEquation p))) := by
  obtain ⟨hL₂', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp n S C jj τ J ε ψ hL hGG hb
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp n S C _ τ hL₂'

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {jF : ℕ} (F : EquivariantBoundaryVariety Λ K jF)

theorem linearPartNorm_mul_le_supIdealNormOnBall (hCy : UntiltFieldIsValued Vp) {V ballCenter : PointSpace Λ K} {g : IdealSheaf Λ K} (ha1 : ∀ Q : UntiltPoint Vp Λ K t, untiltIdealNorm ballCenter g Q ≤ 1)
    {c : ZariskiChart p (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V} {P : UntiltPoint Vp Λ K t} {jj : c.S →+* WittVector p O} {τ : Fin c.n → O}
    {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} (hL : IsChartLift c (AlgHom.id Λ K) P jj τ)
    (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jj J) {a : c.A} {s : c.S} (hs : Ideal.Quotient.mk _ s = c.fch.ι a)
    (hgen : ∀ (Q : UntiltPoint Vp Λ K t) jQ τQ, IsChartLift c (AlgHom.id Λ K) Q jQ τQ → Q.seminorm (a : K) ≤ untiltIdealNorm ballCenter g Q)
    {w : WittVector p O} (ha : jj s = w * jj (c.C.definingEquation p)) {h : MvPowerSeries (Fin c.n) (WittVector p O)}
    (hΦ : J (c.C.definingEquation p) = distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) h) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (linearPartNorm Vp (MvPowerSeries.constantCoeff (J (c.C.definingEquation p)))
      (J s - algebraMap (WittVector p O) _ w * J (c.C.definingEquation p)) : ℝ) * r ≤
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F V ballCenter g P r true := by
  have hs0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F V ballCenter g P r true := supIdealNormOnBall_nonneg F
  have hSL := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.schwarzLemmaLinearTerm Vp c.n (∏ i, τ i ^ c.C.α i) h
    (J s - algebraMap (WittVector p O) _ w * J (c.C.definingEquation p))
    hL.2.1.2.2 (constantCoeff_sub_mul_definingEquation_eq_zero hGG ha)).2 r.toNNReal ⟨_, hs0⟩ (Real.toNNReal_pos.2 hr0) (Real.toNNReal_le_one.2 hr1)
    (fun ε ψ hb hrad => by
      rw [← hΦ, untiltNorm_sub_mul_definingEquation s w ψ (isDistinguished_definingEquation_of_isOpenUnitBallPoint hL.2.1 hGG hb)]
      have hr' : (ballRadius Vp ε : ℝ) < r := by
        have := NNReal.coe_lt_coe.2 hrad; rwa [Real.coe_toNNReal _ hr0.le] at this
      exact NNReal.coe_le_coe.1 (untiltNorm_le_supIdealNormOnBall F hCy ha1 hL hGG hs hgen hb hr'))
  rw [← hΦ] at hSL
  have := NNReal.coe_le_coe.2 hSL
  rwa [NNReal.coe_mul, Real.coe_toNNReal _ hr0.le] at this

theorem seminorm_le_max_linearPartNorm_of_chartDistance_le (hCy : UntiltFieldIsValued Vp) (hAC : MonicPolynomialsHaveRoots Vp) {V ballCenter : PointSpace Λ K} {g : IdealSheaf Λ K}
    (ha1 : ∀ Q : UntiltPoint Vp Λ K t, untiltIdealNorm ballCenter g Q ≤ 1)
    {c : ZariskiChart p (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V} {P : UntiltPoint Vp Λ K t} {jj : c.S →+* WittVector p O} {τ : Fin c.n → O}
    {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} (hL : IsChartLift c (AlgHom.id Λ K) P jj τ)
    (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jj J) {a : c.A} {s : c.S} (hs : Ideal.Quotient.mk _ s = c.fch.ι a)
    (hgen : ∀ (Q : UntiltPoint Vp Λ K t) jQ τQ, IsChartLift c (AlgHom.id Λ K) Q jQ τQ → Q.seminorm (a : K) ≤ untiltIdealNorm ballCenter g Q)
    {w : WittVector p O} (ha : jj s = w * jj (c.C.definingEquation p)) {h : MvPowerSeries (Fin c.n) (WittVector p O)}
    (hΦ : J (c.C.definingEquation p) = distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) h) {Q : UntiltPoint Vp Λ K t} {jQ : c.S →+* WittVector p O}
    {τQ : Fin c.n → O} (hLQ : IsChartLift c (AlgHom.id Λ K) Q jQ τQ) (hN : IsNear Vp c.C jj jQ) {ρ : ℝ}
    (hdV : (chartDistance Vp c.C jj jQ : ℝ) ≤ ρ) (hρ1 : ρ < 1) :
    Q.seminorm (a : K) ≤ max ((linearPartNorm Vp (MvPowerSeries.constantCoeff (J (c.C.definingEquation p)))
      (J s - algebraMap (WittVector p O) _ w * J (c.C.definingEquation p)) : ℝ) * ρ)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F V ballCenter g P 1 true * ρ ^ 2) := by
  have hdQ : IsDistinguished Vp (jQ (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jQ τQ hLQ.2.1
  have hd1 : chartDistance Vp c.C jj jQ < 1 := by
    have h' := hdV.trans_lt hρ1
    exact_mod_cast h'
  obtain ⟨ε, ψ, hb, hspan, hcong⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointSurjective Vp c.n c.S hAC c.C jj jQ τ τQ J hL.2.1 hLQ.2.1 hGG hN hd1
  have hψv : ∀ s, untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s)) = untiltNorm Vp (jQ (c.C.definingEquation p)) (jQ s) := fun s => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan]
    exact ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdQ).2.2.2.2.2.2.1 _ _ (hcong s)).symm
  obtain ⟨-, hrad⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C jj τ J ε ψ hL.2.1 hGG hb
  have hradeq : ballRadius Vp ε = chartDistance Vp c.C jj jQ := by
    rw [← hrad]
    unfold chartDistance
    refine Finset.sup_congr rfl fun i _ => ?_
    have e1 : (ψ.toRingHom.comp J) (c.C.definingEquation p) = ψ (J (c.C.definingEquation p)) := rfl
    rw [e1, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan]
    congr 1
    apply (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdQ).2.2.2.2.2.2.1
    have e2 : ((ψ.toRingHom.comp J) (c.C.coord i) - jj (c.C.coord i)) - (jQ (c.C.coord i) - jj (c.C.coord i)) =
        -(jQ (c.C.coord i) - ψ (J (c.C.coord i))) := by
      show (ψ (J (c.C.coord i)) - jj (c.C.coord i)) - (jQ (c.C.coord i) - jj (c.C.coord i)) = _; ring
    rw [e2]
    exact (Ideal.neg_mem_iff _).2 (hcong _)
  have hradρ : (ballRadius Vp ε : ℝ) ≤ ρ := by rw [hradeq]; exact hdV
  have hS1 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall F V ballCenter g P 1 true := supIdealNormOnBall_nonneg F
  have hSL := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.schwarzLemmaLinearTerm Vp c.n (∏ i, τ i ^ c.C.α i) h
    (J s - algebraMap (WittVector p O) _ w * J (c.C.definingEquation p))
    hL.2.1.2.2 (constantCoeff_sub_mul_definingEquation_eq_zero hGG ha)).1 ⟨_, hS1⟩ (fun ε' ψ' hb' => by
      rw [← hΦ, untiltNorm_sub_mul_definingEquation s w ψ' (isDistinguished_definingEquation_of_isOpenUnitBallPoint hL.2.1 hGG hb')]
      exact NNReal.coe_le_coe.1 (untiltNorm_le_supIdealNormOnBall F hCy ha1 hL hGG hs hgen hb' (r := 1)
        (by exact_mod_cast Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation.ballRadius_lt_one Vp hb'.1)))
    ε ψ hb
  rw [← hΦ, untiltNorm_sub_mul_definingEquation s w ψ (isDistinguished_definingEquation_of_isOpenUnitBallPoint hL.2.1 hGG hb)] at hSL
  have hSL' := NNReal.coe_le_coe.2 hSL
  push_cast at hSL'
  rw [seminorm_eq_of_isChartLift hCy hLQ a s hs, ← hψv s]
  refine hSL'.trans (max_le_max (mul_le_mul_of_nonneg_left hradρ (by positivity)) ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hradρ 2) hS1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.SchwarzLemma
