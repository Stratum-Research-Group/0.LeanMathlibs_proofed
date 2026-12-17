import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.UntiltIdealNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm.supNormOnBallEqSupGenerators_of_existsLiftNear (k : Type u) [CommRing k] (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) : SupNormOnBallEqSupGenerators k := by
  intro K _ _ _ p _ O _ _ _ Vp m t l F V hsc1 hAC hM hsep c I H lf hlf hI P j τ hP hD r hr
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hN : UntiltNormIsValuation Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  set Sset : Set ℝ := {t | ∃ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P Q r false ∧
    t = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I Q} with hSset
  have hup : ∀ t ∈ Sset, t ≤ ((H.sup fun a => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r (lf a) : NNReal) : ℝ) := by
    rintro t ⟨Q, hQ, rfl⟩
    obtain ⟨j', τ', hL', hsc, hd⟩ := hBR K K p O Vp (m := m) (t := t) hAC hC (pullback F.X F.π) V hsep
      (AlgHom.id k K) c P Q j τ r false hP hr.le (fun _ => hr) hQ
    refine (untiltIdealNorm_le_sup_untiltNorm hsep c I H lf hlf hI hL').trans ?_
    have hd' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' ≤ r := by simpa using hd
    have hD' : IsDistinguished Vp (j' (c.C.definingEquation p)) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j' τ' hL'.2.1
    refine NNReal.coe_le_coe.2 (Finset.sup_mono_fun fun h _ => ?_)
    refine le_csSup ⟨1, ?_⟩ ⟨j', τ', hL'.2.1, hD', hsc, hd', rfl⟩
    rintro _ ⟨j'', τ'', -, -, -, -, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_le_one Vp _ _
  have hPball : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P P r false := by
    refine ⟨c, j, j, τ, τ, hP, hP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.isNear_refl Vp c.C j, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.chartDistance_self Vp hN hD]; exact zero_le
  have hne : Sset.Nonempty := ⟨_, P, hPball, rfl⟩
  have hbdd : BddAbove Sset := ⟨_, hup⟩
  refine le_antisymm (csSup_le hne hup) ?_
  have h0 : 0 ≤ sSup Sset := Real.sSup_nonneg (by rintro _ ⟨Q, -, rfl⟩; exact untiltIdealNorm_nonneg I Q)
  have key : ∀ a ∈ H, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r (lf a) ≤ (⟨sSup Sset, h0⟩ : NNReal) := by
    intro h hh
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall
    refine csSup_le ⟨_, j, τ, hP.2.1, hD, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.isNear_refl Vp c.C j,
      by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.chartDistance_self Vp hN hD]; exact zero_le, rfl⟩ ?_
    rintro x ⟨j', τ', hL, hD', hsc, hd, rfl⟩
    obtain ⟨Q, -, hQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_untiltPoint_mem_untiltTube_isChartLift F hsc1 V hM c j' τ' hL hD'
    have hQb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P Q r false := by
      refine ⟨c, j, j', τ, τ', hP, hQ, hsc, ?_⟩
      simpa using hd
    show (untiltNorm Vp (j' (c.C.definingEquation p)) (j' (lf h)) : ℝ) ≤ sSup Sset
    exact (untiltNorm_le_untiltIdealNorm hsep c I H lf hlf hI hQ hh).trans (le_csSup hbdd ⟨Q, hQb, rfl⟩)
  have hfin : (H.sup fun a => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r (lf a)) ≤ (⟨sSup Sset, h0⟩ : NNReal) :=
    Finset.sup_le key
  exact NNReal.coe_le_coe.2 hfin

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.ChartLiftSupNorm
