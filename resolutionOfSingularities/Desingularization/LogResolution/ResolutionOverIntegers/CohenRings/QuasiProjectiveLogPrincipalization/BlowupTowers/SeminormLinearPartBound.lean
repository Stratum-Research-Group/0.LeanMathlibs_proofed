import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryNormAt
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra (openUnitBallIdeal valuation_nonneg valuation_mul valuation_add_le_max)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem seminorm_le_max_linearPartNorm_mul_of_isNear (hCy : UntiltFieldIsValued Vp) (hAC : MonicPolynomialsHaveRoots Vp)
    {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {jj : c.S →+* WittVector p O} {τ : Fin c.n → O}
    {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} (hL : IsChartLift c (AlgHom.id Λ K) P jj τ)
    (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jj J) {a : c.A} {s : c.S} (hs : Ideal.Quotient.mk _ s = c.fch.ι a)
    {w : WittVector p O} (ha : jj s = w * jj (c.C.definingEquation p)) {h : MvPowerSeries (Fin c.n) (WittVector p O)}
    (hΦ : J (c.C.definingEquation p) = distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) h) {Q : UntiltPoint Vp Λ K t} {jQ : c.S →+* WittVector p O}
    {τQ : Fin c.n → O} (hLQ : IsChartLift c (AlgHom.id Λ K) Q jQ τQ) (hN : IsNear Vp c.C jj jQ) {ρ : ℝ}
    (hdV : (chartDistance Vp c.C jj jQ : ℝ) ≤ ρ) (hρ1 : ρ < 1) :
    Q.seminorm (a : K) ≤ max ((linearPartNorm Vp (MvPowerSeries.constantCoeff (J (c.C.definingEquation p)))
      (J s - algebraMap (WittVector p O) _ w * J (c.C.definingEquation p)) : ℝ) * ρ)
      (ρ ^ 2) := by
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
  have hSL := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.schwarzLemmaLinearTerm Vp c.n (∏ i, τ i ^ c.C.α i) h
    (J s - algebraMap (WittVector p O) _ w * J (c.C.definingEquation p))
    hL.2.1.2.2 (SchwarzLemma.constantCoeff_sub_mul_definingEquation_eq_zero hGG ha)).1 1 (fun ε' ψ' hb' =>
      (ChartDistanceProperties.untiltNormIsValuation Vp _ (by rw [← hΦ]; exact SchwarzLemma.isDistinguished_definingEquation_of_isOpenUnitBallPoint hL.2.1 hGG hb')).2.2.2.2.2.1 _) ε ψ hb
  rw [← hΦ, SchwarzLemma.untiltNorm_sub_mul_definingEquation s w ψ (SchwarzLemma.isDistinguished_definingEquation_of_isOpenUnitBallPoint hL.2.1 hGG hb)] at hSL
  have hSL' := NNReal.coe_le_coe.2 hSL
  push_cast at hSL'
  rw [seminorm_eq_of_isChartLift hCy hLQ a s hs, ← hψv s]
  refine hSL'.trans (max_le_max (mul_le_mul_of_nonneg_left hradρ (by positivity)) ?_)
  rw [one_mul]
  exact pow_le_pow_left₀ (by positivity) hradρ 2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
