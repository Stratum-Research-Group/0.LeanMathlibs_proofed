import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ApproximateTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem exists_untiltPoint_inUnitBall_of_isOpenUnitBallPoint (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {jj : c.S →+* WittVector p O}
    {τ : Fin c.n → O} {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)}
    (hL : IsChartLift c (AlgHom.id Λ K) P jj τ) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jj J)
    (hd : IsDistinguished Vp (jj (c.C.definingEquation p))) {ε : Fin c.n → O}
    {ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hb : IsOpenUnitBallPoint Vp ε ψ) :
    ∃ Q : UntiltPoint Vp Λ K t, InUnitBall π U P Q ∧
      IsCenter Q (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c jj))) ∧
      IsChartLift c (AlgHom.id Λ K) Q (ψ.toRingHom.comp J) τ ∧
      ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
        Q.seminorm (a : K) = untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s)) := by
  have hLift : IsLift Vp c.C (ψ.toRingHom.comp J) τ :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C jj τ J ε ψ hL.2.1 hGG hb).1
  have hDist : IsDistinguished Vp ((ψ.toRingHom.comp J) (c.C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C _ τ hLift
  have hSame : HasSameCenter Vp jj (ψ.toRingHom.comp J) :=
    hasSameCenter_of_near (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear Vp c.n c.S c.C jj J ε ψ hGG hb) hDist
  obtain ⟨Q, -, hLQ, hcQ0, hv, -⟩ := exists_untiltPoint_isChartLift_of_lift hCy c hLift hDist (untiltFieldNorm_residueOfChart_lt_one_of_hasSameCenter hCy hL hSame hDist)
  have hcQ : IsCenter Q (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c jj))) := by
    rw [openUnitBallIdeal_eq_of_hasSameCenter hCy c hSame hd hDist]
    exact hcQ0
  have hMem : localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c jj)) ∈ U :=
    c.sub ⟨_, inferInstance, rfl⟩
  refine ⟨Q, ⟨_, hMem, inIntrinsicUnitBall_of_isOpenUnitBallPoint hCy hL hGG hb hLQ hd hcQ⟩, hcQ, hLQ, ?_⟩
  intro a s hs
  exact hv a s hs

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
