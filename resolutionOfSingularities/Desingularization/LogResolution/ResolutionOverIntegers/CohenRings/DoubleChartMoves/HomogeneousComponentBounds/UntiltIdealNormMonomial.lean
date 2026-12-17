import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.TubeMembershipOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.Denominators   

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm.seminorm_eq_of_spanIn_eq (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {R : Subalgebra k K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {a b : K}
    (ha : a ∈ R) (hb : b ∈ R) (h : spanIn R {a} = spanIn R {b}) : P.seminorm a = P.seminorm b := by
  have key : ∀ {a b : K}, a ∈ R → b ∈ R → spanIn R {a} = spanIn R {b} → P.seminorm a ≤ P.seminorm b := by
    intro a b ha hb h
    have hmem : a ∈ spanIn R {b} := by rw [← h]; exact Submodule.subset_span rfl
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    rw [← hr]; change P.seminorm ((r : K) * b) ≤ _
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_mul hC P (hc.1 r.2) (hc.1 hb)]
    have h1 := (hc.2 _ r.2).1
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P b
    nlinarith
  exact le_antisymm (key ha hb h) (key hb ha h.symm)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm.untiltIdealNormEqMonomialNorm : UntiltIdealNormEqMonomialNorm.{u} := by
  intro k K _ _ _ _ p _ O _ _ _ Vp m t l F V T r₀ hM hsep hinv hT hr0 c γ hγ P j τ hL hD
  classical
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨R', hR'sp, hcen⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.exists_isCenter_of_le hC P c.A hL.1
  have hR'V : R' ∈ V := c.sub hR'sp
  obtain ⟨m', hmM, hTm⟩ := hinv.2.2 R' hR'V
  have hmR : m' ∈ R' := hmM.1
  have hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P = P.seminorm m' := TorusTwistLocalization.untiltIdealNorm_eq_seminorm_of_span_singleton hC hsep hR'V hcen hmR hTm
  set y : c.A := ∏ i, c.xA i ^ c.C.α i with hy
  have hyR : (y : K) ∈ R' := by
    obtain ⟨q, -, rfl⟩ := hR'sp
    exact Algebra.subset_adjoin (Or.inl y.2)
  have hspan : spanIn R' {m' ^ r₀} = spanIn R' {(y : K)} := by
    rw [← hT R' hR'V m' hTm, c.pi R' hR'sp]
  have hv1 : P.seminorm (m' ^ r₀) = P.seminorm (y : K) :=
    seminorm_eq_of_spanIn_eq hC P hcen (R'.pow_mem hmR _) hyR hspan
  have hs : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (∏ i, c.C.coord i ^ c.C.α i) = c.fch.ι y := by
    simp only [hy, map_prod, map_pow, c.hx]
  have hv2 : P.seminorm (y : K) = (untiltNorm Vp (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ c.C.α i)) : ℝ) := by
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift hC hL y _ hs
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hC hL)]
    simpa using h
  rw [TorusTwistLocalization.seminorm_pow hC P (hcen.1 hmR), hv2] at hv1
  have hα : (∏ i, c.C.coord i ^ c.C.α i) = (∏ i, c.C.coord i ^ γ i) ^ r₀ := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hγ i, ← pow_mul, mul_comm]
  rw [hα, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_pow Vp hD] at hv1
  rw [hu]
  refine (pow_left_inj₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P m') (by positivity) hr0.ne').1 ?_
  rw [hv1]; push_cast; rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm
