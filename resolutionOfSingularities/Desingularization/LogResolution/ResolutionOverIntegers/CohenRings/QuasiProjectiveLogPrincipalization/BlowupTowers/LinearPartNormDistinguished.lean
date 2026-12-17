import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ApproximateTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter MvPowerSeries
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem ballRadius_lt_one_of_isOpenUnitBallPoint {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hb : IsOpenUnitBallPoint Vp ε ψ) :
    ballRadius Vp ε < 1 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius
  exact (Finset.sup_lt_iff (by simp)).2 fun i _ => hb.1 i

theorem linearPartNorm_sub_algebraMap {n : ℕ} (ξ : (WittVector p O)) (F : MvPowerSeries (Fin n) (WittVector p O)) (a : (WittVector p O)) :
    linearPartNorm Vp ξ (F - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) a) = linearPartNorm Vp ξ F := by
  unfold linearPartNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [map_sub, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C, if_neg (by simp), sub_zero]

theorem untiltNorm_le_max_of_isDistinguished {ξ ξ' : (WittVector p O)} (hξ : IsDistinguished Vp ξ) (hξ' : IsDistinguished Vp ξ') (z : (WittVector p O)) :
    untiltNorm Vp ξ' z ≤ max (untiltNorm Vp ξ z) (untiltNorm Vp ξ' ξ) := by
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  have hN' := ChartDistanceProperties.untiltNormIsValuation Vp ξ' hξ'
  obtain ⟨c, hc⟩ := hN.2.2.2.2.2.2.2.2.1 z
  have hz : z ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
    (hN.2.2.2.1 z c).1 hc.le
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hz
  rw [hc]
  refine (hN'.2.2.1 _ _).trans (max_le_max ?_ ?_)
  · rw [hN'.2.1, hN'.1]
    exact mul_le_of_le_one_left zero_le (hN'.2.2.2.2.2.1 a)
  · rw [hN'.2.1]
    exact mul_le_of_le_one_left zero_le (hN'.2.2.2.2.2.1 b)

theorem linearPartNorm_le_max_of_mem_boundaryMonoid (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} {τ : Fin c.n → O}
    (hL₁ : IsChartLift c (AlgHom.id Λ K) P j τ) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J)
    (hd : IsDistinguished Vp (j (c.C.definingEquation p))) {x0 : K}
    (hm : x0 ∈ boundaryMonoid π (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j))))
    {a1 b1 : c.A} {x1 y1 : c.S} (hx1 : Ideal.Quotient.mk _ x1 = c.fch.ι a1) (hy1' : Ideal.Quotient.mk _ y1 = c.fch.ι b1)
    (e1 : x0 * (b1 : K) = (a1 : K)) (hb1 : b1 ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) :
    linearPartNorm Vp (j (c.C.definingEquation p)) (J x1) ≤ max (untiltNorm Vp (j (c.C.definingEquation p)) (j x1)) (Vp.v (∏ i, τ i ^ c.C.α i)) := by
  set R := localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) with hRdef
  have hRA : R ∈ spec c.A := ⟨_, inferInstance, rfl⟩
  have hpiR := c.pi R hRA
  have hιg := toQuotient_prod_pow_eq_mk c
  have hxπ : (((∏ i, c.xA i ^ c.C.α i : c.A) : c.A) : K) ∈ π R := by
    rw [hpiR]
    exact Submodule.subset_span rfl
  obtain ⟨-, N, hN⟩ := hm.2.2 hxπ
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hN
  rw [Subalgebra.smul_def] at hr
  obtain ⟨a2, b2, hb2, e2⟩ := exists_mul_eq_of_mem_localizationAt c.A _ inferInstance (r : K) r.2
  obtain ⟨x2, hx2⟩ := exists_toQuotient_eq_mk c a2
  obtain ⟨y2, hy2'⟩ := exists_toQuotient_eq_mk c b2
  have hK : ((a1 * a2 - (∏ i, c.xA i ^ c.C.α i) ^ N * b1 * b2 : c.A) : K) = 0 := by
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [← e1, ← e2, ← hr]
    ring
  have hA : a1 * a2 - (∏ i, c.xA i ^ c.C.α i) ^ N * b1 * b2 = 0 := Subtype.ext hK
  have hι : c.fch.ι (a1 * a2 - (∏ i, c.xA i ^ c.C.α i) ^ N * b1 * b2) =
      Ideal.Quotient.mk _ (x1 * x2 - c.C.monomial ^ N * y1 * y2) := by
    simp only [map_sub, map_mul, map_pow, hιg, ← hx1, ← hx2, ← hy1', ← hy2']
  rw [hA, map_zero] at hι
  have hker : x1 * x2 - c.C.monomial ^ N * y1 * y2 ∈ Ideal.span {c.C.definingEquation p} :=
    Ideal.Quotient.eq_zero_iff_mem.1 hι.symm
  obtain ⟨d, hdFF⟩ := Ideal.mem_span_singleton'.1 hker
  obtain ⟨h, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.formalExpansionEquationIsDistinguishedSeries Vp c.C j τ J hL₁.2.1 hGG
  obtain ⟨Wu, hWu⟩ := exists_unit_formalExpansion_monomial_eq_teichmuller_mul hL₁.2.1 hGG
  have hy1 : untiltNorm Vp (j (c.C.definingEquation p)) (j y1) = 1 :=
    le_antisymm ((ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.2.1 _)
      (not_lt.1 fun h => hb1 ((mem_openUnitBallIdeal_iff hCy c hd b1 y1 hy1').2 h))
  obtain ⟨-, hJy1⟩ := isUnit_formalExpansion_of_untiltNorm_eq_one hGG hd hy1
  have hy2 : untiltNorm Vp (j (c.C.definingEquation p)) (j y2) = 1 :=
    le_antisymm ((ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.2.2.2.2.1 _)
      (not_lt.1 fun h => hb2 ((mem_openUnitBallIdeal_iff hCy c hd b2 y2 hy2').2 h))
  obtain ⟨-, hJy2⟩ := isUnit_formalExpansion_of_untiltNorm_eq_one hGG hd hy2
  set π₀ := ∏ i, τ i ^ c.C.α i with hπ₀def
  have hrel : J x1 * J x2 - algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O))
      (WittVector.teichmuller p (π₀ ^ N)) *
      (((Wu ^ N : (MvPowerSeries (Fin c.n) (WittVector p O))ˣ) : MvPowerSeries (Fin c.n) (WittVector p O)) *
        J y1 * J y2) ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
    have e := congrArg J hdFF
    rw [map_mul, hΦ, map_sub, map_mul, map_mul, map_mul, map_pow, hWu] at e
    rw [Ideal.mem_span_singleton']
    refine ⟨J d, ?_⟩
    rw [e, Units.val_pow_eq_pow_val, map_pow, map_pow]
    ring
  have hw : IsUnit (((Wu ^ N : (MvPowerSeries (Fin c.n) (WittVector p O))ˣ) :
      MvPowerSeries (Fin c.n) (WittVector p O)) * J y1 * J y2) :=
    ((Units.isUnit _).mul hJy1).mul hJy2
  have hπ₀ : Vp.v π₀ < 1 := hL₁.2.1.2.2
  have hc : π₀ ^ N ≠ 0 := by
    intro h0
    have h1 := congrArg Vp.v h0
    rw [Valuation.map_pow, Valuation.map_zero] at h1
    exact hL₁.2.1.2.1 (Vp.eq_zero _ (pow_eq_zero_iff'.1 h1).1)
  have eccΦ : MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h) = j (c.C.definingEquation p) := by
    rw [← hΦ, hGG.1]
  have hcc0 : MvPowerSeries.constantCoeff (J x1 - algebraMap (WittVector p O)
      (MvPowerSeries (Fin c.n) (WittVector p O)) (j x1)) = 0 := by
    rw [map_sub, SchwarzLemmaLinearPart.constantCoeff_algebraMap, hGG.1, sub_self]
  set s : NNReal := max (untiltNorm Vp (j (c.C.definingEquation p)) (j x1)) (Vp.v π₀) with hs
  have hyp : ∀ (ε : Fin c.n → O) (ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[(WittVector p O)] (WittVector p O)),
      IsOpenUnitBallPoint Vp ε ψ → ballRadius Vp ε < 1 →
      untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ (J x1 - algebraMap (WittVector p O)
        (MvPowerSeries (Fin c.n) (WittVector p O)) (j x1))) ≤ s := by
    intro ε ψ hb _
    obtain ⟨h1, b, hvb, hψb, hccb⟩ :=
      ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst Vp c.n π₀ (π₀ ^ N) h (J x1) (J x2) _ hπ₀ hc hw hrel ε ψ hb
    have hdψ : IsDistinguished Vp (ψ (distinguishedPowerSeries π₀ h)) := by
      rw [← hΦ]
      exact SchwarzLemma.isDistinguished_definingEquation_of_isOpenUnitBallPoint hL₁.2.1 hGG hb
    have hN' := ChartDistanceProperties.untiltNormIsValuation Vp _ hdψ
    have eψ : ψ (J x1 - algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O)) (j x1)) =
        (ψ (J x1) - WittVector.teichmuller p b) + (WittVector.teichmuller p b - j x1) := by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [eccΦ, hGG.1] at h1 hccb
    have hvb' : Vp.v b = untiltNorm Vp (j (c.C.definingEquation p)) (j x1) := hvb.trans h1
    rw [eψ]
    refine (hN'.2.2.1 _ _).trans (max_le ?_ ?_)
    · exact (hψb.trans_eq hvb').le.trans (le_max_left _ _)
    · refine (untiltNorm_le_max_of_isDistinguished hd hdψ _).trans (max_le ?_ ?_)
      · have e3 : WittVector.teichmuller p b - j x1 = -(j x1 - WittVector.teichmuller p b) := by ring
        rw [e3, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_neg Vp hd]
        exact (hccb.trans_eq hvb').le.trans (le_max_left _ _)
      · have hB1 := ChartDistanceProperties.untiltDistLeMulRadius Vp c.n π₀ h ε ψ (SchwarzLemmaLinearPart.constantCoeffAlgHom c.n) hπ₀ hb (SchwarzLemmaLinearPart.isOpenUnitBallPoint_constantCoeffAlgHom Vp c.n)
        rw [SchwarzLemmaLinearPart.constantCoeffAlgHom_apply, eccΦ] at hB1
        exact hB1.trans ((mul_le_of_le_one_right zero_le (ballRadius_lt_one_of_isOpenUnitBallPoint hb).le).trans (le_max_right _ _))
  have hSL := (ChartDistanceProperties.schwarzLemmaLinearTerm Vp c.n π₀ h (J x1 - algebraMap (WittVector p O)
    (MvPowerSeries (Fin c.n) (WittVector p O)) (j x1)) hπ₀ hcc0).2 1 s one_pos le_rfl hyp
  rw [eccΦ, linearPartNorm_sub_algebraMap, mul_one] at hSL
  exact hSL

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
