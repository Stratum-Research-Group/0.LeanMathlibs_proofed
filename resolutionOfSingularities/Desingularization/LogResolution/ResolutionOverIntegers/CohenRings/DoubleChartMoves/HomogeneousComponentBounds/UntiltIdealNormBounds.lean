import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TeichmullerTwistNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.UntiltTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltMaxNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm.seminorm_eq_untiltNorm_of_isChartLift {π : IdealSheaf k K} {V : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V) {Q : UntiltPoint Vp k K t} {j' : c.S →+* WittVector p O}
    {τ' : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q j' τ') (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    Q.seminorm (a : K) = (untiltNorm Vp (j' (c.C.definingEquation p)) (j' s) : ℝ) := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift hC hL a s hs
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hC hL)]
  simpa using h

variable {π : IdealSheaf k K} {V : PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm.exists_unique_center_of_isChartLift (hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V) {Q : UntiltPoint Vp k K t}
    {j' : c.S →+* WittVector p O} {τ' : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q j' τ') :
    ∃ R ∈ spec c.A, R ∈ V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R ∧ c.A ≤ R ∧ ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R' → R' = R := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨R, hR, hcR⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.exists_mem_spec_isCenter_of_isChartLift hC c hL
  have hRV : R ∈ V := c.sub hR
  refine ⟨R, hR, hRV, hcR, ?_, fun R' hR' h' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hC hsep Q hR' hRV h' hcR⟩
  obtain ⟨q, -, rfl⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm.untiltIdealNorm_le_sup_untiltNorm (hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V) (I : IdealSheaf k K) (H : Finset c.A)
    (lf : c.A → c.S) (hlf : ∀ a ∈ H, Ideal.Quotient.mk _ (lf a) = c.fch.ι a)
    (hI : ∀ R ∈ spec c.A, I R = spanIn R ((fun a => ((a : c.A) : K)) '' (H : Set c.A)))
    {Q : UntiltPoint Vp k K t} {j' : c.S →+* WittVector p O} {τ' : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q j' τ') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I Q ≤ ((H.sup fun a => untiltNorm Vp (j' (c.C.definingEquation p)) (j' (lf a)) : NNReal) : ℝ) := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨R, hR, hRV, hcR, hAR, huniq⟩ := exists_unique_center_of_isChartLift hsep c hL
  have hSR : (fun a => ((a : c.A) : K)) '' (H : Set c.A) ⊆ R := by
    rintro _ ⟨a, -, rfl⟩; exact hAR a.2
  have hJ := hI R hR
  have hM0 : (0 : ℝ) ≤ ((H.sup fun a => untiltNorm Vp (j' (c.C.definingEquation p)) (j' (lf a)) : NNReal) : ℝ) := NNReal.coe_nonneg _
  have hb : ∀ s ∈ (fun a => ((a : c.A) : K)) '' (H : Set c.A),
      Q.seminorm s ≤ ((H.sup fun a => untiltNorm Vp (j' (c.C.definingEquation p)) (j' (lf a)) : NNReal) : ℝ) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [seminorm_eq_untiltNorm_of_isChartLift c hL a (lf a) (hlf a ha)]
    exact_mod_cast Finset.le_sup (f := fun a => untiltNorm Vp (j' (c.C.definingEquation p)) (j' (lf a))) ha
  have hz : (0 : K) ∈ I R := by rw [hJ]; exact (Submodule.span R _).zero_mem
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine csSup_le ⟨_, R, hRV, hcR, 0, hz, rfl⟩ ?_
  rintro x ⟨R', hR', hcR', f, hf, rfl⟩
  obtain rfl := huniq R' hR' hcR'
  rw [hJ] at hf
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC Q hcR hSR _ hM0 hb f hf).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm.untiltNorm_le_untiltIdealNorm (hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π V) (I : IdealSheaf k K) (H : Finset c.A)
    (lf : c.A → c.S) (hlf : ∀ a ∈ H, Ideal.Quotient.mk _ (lf a) = c.fch.ι a)
    (hI : ∀ R ∈ spec c.A, I R = spanIn R ((fun a => ((a : c.A) : K)) '' (H : Set c.A)))
    {Q : UntiltPoint Vp k K t} {j' : c.S →+* WittVector p O} {τ' : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q j' τ') {a : c.A} (ha : a ∈ H) :
    (untiltNorm Vp (j' (c.C.definingEquation p)) (j' (lf a)) : ℝ) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I Q := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨R, hR, hRV, hcR, hAR, huniq⟩ := exists_unique_center_of_isChartLift hsep c hL
  have hSR : (fun a => ((a : c.A) : K)) '' (H : Set c.A) ⊆ R := by
    rintro _ ⟨a, -, rfl⟩; exact hAR a.2
  have hJ := hI R hR
  rw [← seminorm_eq_untiltNorm_of_isChartLift c hL a (lf a) (hlf a ha)]
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hC Q hRV hcR huniq hSR hJ ?_
  rw [hJ]; exact Submodule.subset_span ⟨a, ha, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm.untiltIdealNorm_nonneg (J : IdealSheaf k K) (Q : UntiltPoint Vp k K t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine Real.sSup_nonneg ?_
  rintro _ ⟨R, -, -, f, -, rfl⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC Q f

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm
