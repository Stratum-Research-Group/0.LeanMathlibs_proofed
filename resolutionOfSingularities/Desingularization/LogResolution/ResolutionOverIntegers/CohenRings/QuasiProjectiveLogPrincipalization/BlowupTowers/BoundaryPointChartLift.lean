import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.EvaluationAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
universe u

theorem exists_boundaryPoint_isChartLift_of_hasSameCenter {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} (hM : ModelProperties Λ) (hPt : ValuativePointProperties Λ)
    {j0 : ℕ} (F : EquivariantBoundaryVariety Λ K j0) {W V : PointSpace Λ K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W)
    (c : ZariskiChart p (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V) {P : UntiltPoint Vp Λ K t} {jP : c.S →+* WittVector p O} {τP : Fin c.n → O}
    (hChartLiftP : IsChartLift c (AlgHom.id Λ K) P jP τP) {jj : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hj : IsLift Vp c.C jj τ) (hHasSameCenter : HasSameCenter Vp jP jj) :
    ∃ Q1 : UntiltPoint Vp Λ K t, Q1 ∈ boundaryPoints (Vp := Vp) (t := t) F V ∧ IsChartLift c (AlgHom.id Λ K) Q1 jj τ := by
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hd : IsDistinguished Vp (jj (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jj τ hj
  obtain ⟨Q1, -, hLift, hcen, hval, hRsp⟩ := exists_untiltPoint_isChartLift_of_lift hCy c hj hd (untiltFieldNorm_residueOfChart_lt_one_of_hasSameCenter hCy hChartLiftP hHasSameCenter hd)
  have hRcsp : localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c jj)) ∈ spec c.A :=
    ⟨_, inferInstance, rfl⟩
  refine ⟨Q1, ?_, hLift⟩
  have hvα : Q1.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
    rw [hval _ c.C.monomial (toQuotient_prod_pow_eq_mk c).symm]
    obtain ⟨Wu, hWu, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hj
    have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
    have he' : jj c.C.monomial = WittVector.teichmuller p (∏ i, τ i ^ c.C.α i) * Wu := he
    rw [he', hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 Wu hWu, mul_one]
  have hvpos : (0 : ℝ) < Vp.v (∏ i, τ i ^ c.C.α i) := by
    exact_mod_cast pos_iff_ne_zero.2 (fun h0 => hj.2.1 (Vp.eq_zero _ h0))
  have hαR : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ Q1.R := (hLift.1 _ (∏ i, c.xA i ^ c.C.α i).2).1
  have hαU : IsUnitIn Q1.R (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) := by
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.eval_ne_zero_iff_isUnitIn Q1 ⟨_, hαR⟩).1 fun h0 => ?_
    have h1 := seminorm_eq_untiltFieldNorm_eval Q1 ⟨_, hαR⟩
    rw [h0, ((hCy _ Q1.dist).2.2.2.2.1 0).2 rfl, hvα] at h1
    exact (ne_of_gt hvpos) (by exact_mod_cast h1)
  have h1pi : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F Q1.R := by
    have hpi := c.pi Q1.R hRsp
    have hm : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈
        spanIn Q1.R {(((∏ i, c.xA i ^ c.C.α i : c.A)) : K)} := Submodule.subset_span rfl
    rw [← hpi] at hm
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.one_mem_spanIn_of_isUnitIn hm hαU
  obtain ⟨hWvar, -, hmod, -, -, hiff⟩ := hM.var hW
  have hRW : Q1.R ∈ W := hVW.1 (c.sub hRsp)
  obtain ⟨hRX, h1X⟩ := (hiff Q1.R).1 ⟨hRW, h1pi⟩
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq Q1
  set Rc := localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c jj)) with hRc
  have hRcW : Rc ∈ W := hVW.1 (c.sub hRcsp)
  have hwc : w.IsCentredAt Rc := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenteredAt_iff_isCenter hw Rc).2 hcen
  have hlt : untiltIdealNorm F.X F.π Q1 < 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.untiltIdealNorm_eq_idealNorm hw]
    rw [← hPt.norm_pull F.var hWvar hmod.1 F.idl ⟨Rc, hRcW, hwc⟩]
    obtain ⟨⟨g, hg, he⟩, -⟩ := hPt.norm (J := pullback F.X F.π) hWvar hRcW hwc (Set.finite_singleton _)
      (Set.singleton_nonempty _)
      (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (∏ i, c.xA i ^ c.C.α i).2)) (c.pi Rc hRcsp)
    rw [Set.mem_singleton_iff] at hg
    rw [he, hg, hw.2, hvα]
    exact_mod_cast hj.2.2
  exact ⟨⟨hRX, h1X, ⟨Rc, c.sub hRcsp, hcen⟩, hlt⟩, hlt⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
