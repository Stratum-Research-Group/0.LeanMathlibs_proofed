import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ReadsThroughBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryPointChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupBallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BallRadiusFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.NormalizationAdjoinQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltNormConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem chartDistance_congr {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j j' j'' : S →+* WittVector p O)
    (hd : IsDistinguished Vp (j' (C.definingEquation p))) (hsp : Ideal.span {j' (C.definingEquation p)} = Ideal.span {j'' (C.definingEquation p)})
    (hm : ∀ s, j' s - j'' s ∈ Ideal.span {j' (C.definingEquation p)}) : chartDistance Vp C j j' = chartDistance Vp C j j'' := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  unfold chartDistance
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hsp, ← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hsp]
  congr 1
  apply hN.2.2.2.2.2.2.1
  have : j' (C.coord i) - j (C.coord i) - (j'' (C.coord i) - j (C.coord i)) = j' (C.coord i) - j'' (C.coord i) := by ring
  rw [this]; exact hm _

theorem seminorm_pow (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {x : K} (hx : x ∈ P.R) (N : ℕ) :
    P.seminorm (x ^ N) = P.seminorm x ^ N := by
  induction N with
  | zero => rw [pow_zero, pow_zero, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_one hCy P]
  | succ N ih => rw [pow_succ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy P (P.R.pow_mem hx N) hx, ih, pow_succ]

theorem seminorm_monomial_eq_valuation (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) :
    P.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  have hd : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  rw [seminorm_eq_of_isChartLift hCy hL _ c.C.monomial (toQuotient_prod_pow_eq_mk c).symm]
  obtain ⟨Wu, hWu, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL.2.1
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  have he' : j c.C.monomial = WittVector.teichmuller p (∏ i, τ i ^ c.C.α i) * Wu := he
  rw [he', hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 Wu hWu, mul_one]

end

theorem inUnitBallOfConstNormOnBall_of_modelProperties {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j0 : ℕ} (F : EquivariantBoundaryVariety Λ K j0) (hPt : ValuativePointProperties Λ) (hM : ModelProperties Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.InUnitBallOfConstNormOnBall Vp t F := by
  intro hAC hCy V V' I hMW hS hI hCo hO hS' P hP ρ hρ hconst Q hQ
  obtain ⟨W, hW, hVW⟩ := hMW
  obtain ⟨c, j, j', τ, τ', hChartLiftP, hLQ, hNear, hd⟩ := hQ
  simp only [if_true] at hd
  have hdj : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C j τ hChartLiftP.2.1
  have hdj' : IsDistinguished Vp (j' (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C j' τ' hLQ.2.1
  obtain ⟨J, hGG⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S c.C j).1
  obtain ⟨h, hJ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.formalExpansionEquationIsDistinguishedSeries Vp c.C j τ J hChartLiftP.2.1 hGG
  have hv : Vp.v (∏ i, τ i ^ c.C.α i) < 1 := hChartLiftP.2.1.2.2
  have hd1 : chartDistance Vp c.C j j' < 1 := lt_of_lt_of_le hd hρ
  obtain ⟨ε, ψ, hψ, hspan, hmod⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointSurjective Vp c.n c.S hAC c.C j j' τ τ' J hChartLiftP.2.1 hLQ.2.1 hGG hNear hd1
  obtain ⟨hLψ, hdψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C j τ J ε ψ hChartLiftP.2.1 hGG hψ
  have hradρ : ballRadius Vp ε < ρ := by
    rw [← hdψ, ← chartDistance_congr c.C j j' (ψ.toRingHom.comp J) hdj' hspan.symm hmod]; exact hd
  have hρpos : 0 < ρ := lt_of_le_of_lt (by positivity) hradρ
  obtain ⟨r, hr⟩ := Vp.exists_val ρ hρpos hρ
  have hr0 : r ≠ 0 := fun h0 => by rw [h0, map_zero] at hr; exact (ne_of_gt hρpos) hr.symm
  obtain ⟨ε₁, hε₁, hεe⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization.exists_eq_mul_of_ballRadius_lt hr0 (hr ▸ hradρ)
  obtain ⟨ψ₁, hψ₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint Vp c.n ε₁ hε₁
  have hψeq : ψ = ψ₁.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r) := by
    refine Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique Vp c.n ε ψ _ hψ ?_
    have := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization.isOpenUnitBallPoint_mul_and_ballRadius_lt hψ₁ hr0).1
    have e : ε = fun i => r * ε₁ i := funext hεe
    rw [e]; exact this
  subst hψeq
  have hLQψ : IsChartLift c (AlgHom.id Λ K) Q ((ψ₁.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) τ := by
    refine ⟨hLQ.1, hLψ, fun a s hs => ?_⟩
    obtain ⟨hm, he⟩ := hLQ.2.2 a s hs
    refine ⟨hm, ?_⟩
    rw [← he]
    congr 1
    rw [Ideal.Quotient.eq, span_untiltGenerator_eq_span_definingEquation hCy hLQ, ← neg_sub, Ideal.neg_mem_iff]
    exact hmod s
  set mP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdj c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c j) with hmP
  have hmPp : mP.IsPrime := inferInstance
  set R1 := localizationAt c.A mP with hR1
  have hcP1 : IsCenter P R1 := isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hChartLiftP hdj
  have hR1sp : R1 ∈ spec c.A := ⟨mP, hmPp, rfl⟩
  have hR1V : R1 ∈ V := c.sub hR1sp
  have hu : ∀ a : c.A, a ∉ mP → IsUnit (chartToDistinguishedQuotient c (r := r) hJ a) := by
    intro a ha
    obtain ⟨s, hs⟩ := exists_toQuotient_eq_mk c a
    rw [hmP, mem_openUnitBallIdeal_iff hCy c hdj a s hs] at ha
    exact isUnit_chartToDistinguishedQuotient_of_untiltNorm_eq_one c hv hGG hJ a s hs
      (le_antisymm ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdj).2.2.2.2.2.1 _) (not_lt.1 ha))
  have hjcc : ((Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n).comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J = j := by
    ext1 s
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller, hGG.1 s]
  have hLPcc : IsChartLift c (AlgHom.id Λ K) P
      (((Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n).comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) τ := by
    rw [hjcc]; exact hChartLiftP
  have rP : ∀ x : R1, ReadsThroughBallPoint (localizationToDistinguishedQuotient c hJ mP hmPp hu) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P x x :=
    readsThroughBallPoint_localizationToDistinguishedQuotient c hJ hLPcc hCy mP hmPp hu
  have rQ : ∀ x : R1, ReadsThroughBallPoint (localizationToDistinguishedQuotient c hJ mP hmPp hu) ψ₁ Q x x := readsThroughBallPoint_localizationToDistinguishedQuotient c hJ hLQψ hCy mP hmPp hu
  obtain ⟨⟨-, -, ⟨R', hR'V', hcR'⟩, -⟩, -⟩ := hP
  obtain ⟨R1', hR1'V, f₀, hf₀I, hf₀0, B, hB, hR'B, hDom⟩ := hO.1 hR'V'
  have hR1eq : R1' = R1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_unique hPt (hM.var hW).1 (hVW.1 hR1'V) (hVW.1 hR1V)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_of_dominates hcR' hDom) hcP1
  subst hR1eq
  obtain ⟨SI, hSIf, hSIA, -, hSI⟩ := hI c.A c.chart c.sub
  have hIR1 : I R1 = spanIn R1 SI := hSI R1 hR1sp
  have hIsub : I R1 ⊆ R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.idealSheaf_subset_of_isOpenSubspace hVW hI hR1V
  have hf₀R1 : f₀ ∈ R1 := hIsub hf₀I
  let L := hSIf.toFinset
  let eL := L.equivFin.symm
  have hLmem : ∀ k, ((eL k : L) : K) ∈ SI := fun k => hSIf.mem_toFinset.1 (eL k).2
  let f : Fin (L.card + 1) → R1 :=
    Fin.cons ⟨f₀, hf₀R1⟩ (fun k => ⟨((eL k : L) : K), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (hSIA (hLmem k))⟩)
  have hfI : ∀ i, (f i : K) ∈ I R1 := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact hf₀I
    · simp only [f, Fin.cons_succ]; rw [hIR1]; exact Submodule.subset_span (hLmem k)
  have hI1 : I R1 ⊆ spanIn R1 (Set.range fun i => (f i : K)) := by
    rw [hIR1]
    apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.spanIn_subset_spanIn
    intro s hs
    apply Submodule.subset_span
    refine ⟨Fin.succ (eL.symm ⟨s, hSIf.mem_toFinset.2 hs⟩), ?_⟩
    simp only [f, Fin.cons_succ, Equiv.apply_symm_apply]
  have hfrac : ∀ x : K, ∃ a ∈ R1, ∃ b ∈ R1, b ≠ 0 ∧ x = a / b := fun x => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := c.chart.2.1 x
    exact ⟨a, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ ha, b, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ hb, hb0, e⟩
  have hR1int : ∀ x : K, IsIntegral R1 x → x ∈ R1 := integrallyClosed_localizationAt c.A c.chart.2.2 mP hmPp
  letI := isFractionRing_of_forall_eq_div R1 hfrac
  haveI := isIntegrallyClosed_of_forall_eq_div R1 hfrac hR1int
  have hBR' : B ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hR'B
  have hle0 : ∀ g ∈ I R1, P.seminorm g ≤ P.seminorm f₀ := by
    intro g hg
    have hgB : g / f₀ ∈ B := hB ▸ div_mem_normalize_adjoin R1 f₀ (I R1) hg
    have hgR' := hBR' hgB
    have e : g = g / f₀ * f₀ := by field_simp
    rw [e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy P (hcR'.1 hgR') (hcP1.1 hf₀R1)]
    calc P.seminorm (g / f₀) * P.seminorm f₀ ≤ 1 * P.seminorm f₀ :=
          mul_le_mul_of_nonneg_right (hcR'.2 _ hgR').1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P _)
      _ = P.seminorm f₀ := one_mul _
  have huiP : untiltIdealNorm V I P = P.seminorm f₀ := by
    apply le_antisymm
    · apply Real.sSup_le _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P _)
      rintro x ⟨R, hRV, hcR, g, hg, rfl⟩
      have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_unique hPt (hM.var hW).1 (hVW.1 hRV) (hVW.1 hR1V) hcR hcP1
      subst this; exact hle0 g hg
    · refine le_csSup ⟨1, ?_⟩ ⟨R1, hR1V, hcP1, f₀, hf₀I, rfl⟩
      rintro x ⟨R, hRV, hcR, g, hg, rfl⟩
      exact (hcR.2 g (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.idealSheaf_subset_of_isOpenSubspace hVW hI hRV hg)).1
  have hxamem : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F R1 := by
    rw [c.pi R1 hR1sp]; exact Submodule.subset_span rfl
  obtain ⟨-, N, hN⟩ := hCo R1 hR1V hxamem
  have hpos : 0 < P.seminorm f₀ := by
    have h1 := (seminorm_le_of_mem_spanIn hCy P hcP1 (fun x hx => hcP1.1 (hIsub hx)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P _)
      hle0 _ hN).2
    have h2 : 0 < P.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) := by
      rw [seminorm_monomial_eq_valuation hCy hChartLiftP]; exact_mod_cast pos_iff_ne_zero.2 (fun h0 => hChartLiftP.2.1.2.1 (Vp.eq_zero _ h0))
    rw [seminorm_pow hCy P (hcP1.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (∏ i, c.xA i ^ c.C.α i).2)) N] at h1
    exact lt_of_lt_of_le (pow_pos h2 N) h1
  obtain ⟨g00, hg00⟩ := Ideal.Quotient.mk_surjective (localizationToDistinguishedQuotient c hJ mP hmPp hu (f 0))
  have hPf0 : P.seminorm f₀ = untiltNorm Vp P.ξ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n g00) := seminorm_eq_untiltNorm_untiltGenerator hCy (rP (f 0)) hg00
  obtain ⟨a, ha⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).2.2.2.2.2.2.2.2.1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n g00)
  have hva : (Vp.v a : ℝ) = P.seminorm f₀ := by rw [hPf0, ha]
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at hva; simp at hva; linarith
  have hΦP : Ideal.span {P.ξ} =
      Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h))} := by
    rw [span_untiltGenerator_eq_span_definingEquation hCy hChartLiftP, ← DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller, ← hJ, hGG.1]
  have hspX : ∀ {X : UntiltPoint Vp Λ K t}
      {ψX : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} {τX : Fin c.n → O},
      IsChartLift c (AlgHom.id Λ K) X ((ψX.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) τX →
      Ideal.span {X.ξ} = Ideal.span {ψX (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h))} := by
    intro X ψX τX hLX
    rw [span_untiltGenerator_eq_span_definingEquation hCy hLX]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, hJ, DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries]
  have hpts : ∀ (ε' : Fin c.n → O)
      (ψ' : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : Fin (L.card + 1) → MvPowerSeries (Fin c.n) (WittVector p O)), IsOpenUnitBallPoint Vp ε' ψ' →
      (∀ i, Ideal.Quotient.mk _ (g i) = localizationToDistinguishedQuotient c hJ mP hmPp hu (f i)) →
      ∀ i, untiltNorm Vp (ψ' (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h))) (ψ' (g i)) ≤ Vp.v a := by
    intro ε' ψ' g hψ' hg i
    obtain ⟨hb', hrad'⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization.isOpenUnitBallPoint_mul_and_ballRadius_lt hψ' hr0
    obtain ⟨hL', hdV'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C j τ J _ _ hChartLiftP.2.1 hGG hb'
    have hd1' : IsDistinguished Vp (((ψ'.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) (c.C.definingEquation p)) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C _ τ hL'
    have hN1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear Vp c.n c.S c.C j J _ _ hGG hb'
    have hSC1 := hasSameCenter_of_near hN1 hd1'
    obtain ⟨Q1, hQ1, hLQ1⟩ := exists_boundaryPoint_isChartLift_of_hasSameCenter hM hPt F hW hVW c hChartLiftP hL' hSC1
    have hin : InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q1 ρ true :=
      ⟨c, j, _, τ, τ, hChartLiftP, hLQ1, hN1, by simp only [if_true]; rw [hdV', ← hr]; exact hrad'⟩
    have hc1 := hconst Q1 hin hQ1
    have hv1 := seminorm_eq_untiltNorm_untiltGenerator hCy (readsThroughBallPoint_localizationToDistinguishedQuotient c hJ hLQ1 hCy mP hmPp hu (f i)) (hg i)
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (hspX hLQ1)] at hv1
    have hcQ1 : IsCenter Q1 R1 := by
      have := isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hLQ1 hd1'
      rwa [← openUnitBallIdeal_eq_of_hasSameCenter hCy c hSC1 hdj hd1'] at this
    have hle : Q1.seminorm (f i) ≤ untiltIdealNorm V I Q1 := by
      refine le_csSup ⟨1, ?_⟩ ⟨R1, hR1V, hcQ1, f i, hfI i, rfl⟩
      rintro x ⟨R, hRV, hcR, g, hg, rfl⟩
      exact (hcR.2 g (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.idealSheaf_subset_of_isOpenSubspace hVW hI hRV hg)).1
    have : (untiltNorm Vp (ψ' (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h))) (ψ' (g i)) : ℝ) ≤ Vp.v a := by
      rw [← hv1, hva, ← huiP, ← hc1]; exact hle
    exact_mod_cast this
  have hcen : ∀ g₀ : MvPowerSeries (Fin c.n) (WittVector p O),
      Ideal.Quotient.mk _ g₀ = localizationToDistinguishedQuotient c hJ mP hmPp hu (f 0) →
      untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h)))
        (MvPowerSeries.constantCoeff g₀) = Vp.v a := by
    intro g₀ hg₀
    have h1 := seminorm_eq_untiltNorm_untiltGenerator hCy (rP (f 0)) hg₀
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hΦP, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply] at h1
    have : (untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h)))
        (MvPowerSeries.constantCoeff g₀) : ℝ) = Vp.v a := by rw [← h1, hva]; rfl
    exact_mod_cast this
  have hver := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.untiltNorm_eq_of_constantCoeff_eq_of_le (localizationToDistinguishedQuotient c hJ mP hmPp hu) hv f a ha0 hpts hcen
  have hf0ne : f 0 ≠ 0 := fun h0 => hf₀0 (congrArg Subtype.val h0)
  obtain ⟨κ, hκ⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.integralClosureLiftsToQuotient Vp c.n (↥R1) (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h)
    (localizationToDistinguishedQuotient c hJ mP hmPp hu) L.card f a hv ha0 hf0ne hver
  have hf0eq : (f 0 : K) = f₀ := by simp [f]
  subst hB
  rw [← hf0eq] at hR'B
  let θ := κ.comp (normalizationToIntegralClosure R1 f hI1)
  have hθR1 : ∀ (x : K) (hx : x ∈ R1) (hxB : x ∈ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪
      (fun g => g / (f 0 : K)) '' I R1))), θ ⟨x, hxB⟩ = localizationToDistinguishedQuotient c hJ mP hmPp hu ⟨x, hx⟩ := by
    intro x hx hxB
    have e := normalizationToIntegralClosure_apply_of_mem R1 f hI1 hx hxB
    have hmem : algebraMap R1 (FractionRing R1) ⟨x, hx⟩ ∈ integralClosureAdjoin R1 f := e ▸ (normalizationToIntegralClosure R1 f hI1 ⟨x, hxB⟩).2
    have e2 : normalizationToIntegralClosure R1 f hI1 ⟨x, hxB⟩ = ⟨_, hmem⟩ := Subtype.ext e
    show κ (normalizationToIntegralClosure R1 f hI1 ⟨x, hxB⟩) = _
    rw [e2]; exact hκ _ hmem
  have hf0B : (f 0 : K) ∈ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I R1)) :=
    le_normalization_adjoin_union_div R1 _ _ (f 0).2
  have readB : ∀ (X : UntiltPoint Vp Λ K t)
      (ψX : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      (∀ x : R1, ReadsThroughBallPoint (localizationToDistinguishedQuotient c hJ mP hmPp hu) ψX X x x) →
      (∀ hx : (f 0 : K) ∈ X.R, X.η ⟨f 0, hx⟩ ≠ 0) →
      ∀ b : normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I R1)),
        ReadsThroughBallPoint θ ψX X b b := by
    intro X ψX rX hne b
    have : IsDomain (UntiltRing Vp X.ξ) := (hCy _ X.dist).2.1
    obtain ⟨M, hM'⟩ := exists_mul_pow_mem_of_mem_normalize R1 hR1int (f 0).2 hIsub b b.2
    have r1 : ReadsThroughBallPoint θ ψX X ((f 0 : K) ^ M) (⟨f 0, hf0B⟩ ^ M) :=
      readsThroughBallPoint_congr (rX ⟨(f 0 : K) ^ M, R1.pow_mem (f 0).2 M⟩)
        (by rw [map_pow, hθR1 _ (f 0).2 hf0B, ← map_pow]; rfl)
    have r2 : ReadsThroughBallPoint θ ψX X (b * (f 0 : K) ^ M) (b * ⟨f 0, hf0B⟩ ^ M) :=
      readsThroughBallPoint_congr (rX ⟨_, hM'⟩) (by rw [← hθR1 _ hM' (Subalgebra.mul_mem _ b.2 (Subalgebra.pow_mem _ hf0B M))]; rfl)
    have hne' : X.η ⟨(f 0 : K) ^ M, r1.1⟩ ≠ 0 := by
      have hx0 : (f 0 : K) ∈ X.R := (rX (f 0)).1
      have : (⟨(f 0 : K) ^ M, r1.1⟩ : X.R) = (⟨f 0, hx0⟩ : X.R) ^ M := rfl
      rw [this, map_pow]; exact pow_ne_zero _ (hne hx0)
    exact readsThroughBallPoint_of_mul hCy r1 hne' r2 (pow_ne_zero _ (by rw [hf0eq]; exact hf₀0))
  have rPB := readB P (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) rP
    (fun hx => eval_ne_zero_of_seminorm_ne_zero hCy P hx (by rw [hf0eq]; exact ne_of_gt hpos))
  choose gfam hgfam using fun i => Ideal.Quotient.mk_surjective (localizationToDistinguishedQuotient c hJ mP hmPp hu (f i))
  have hQf0 : Q.seminorm (f 0) ≠ 0 := by
    have h1 := seminorm_eq_untiltNorm_untiltGenerator hCy (rQ (f 0)) (hgfam 0)
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (hspX hLQψ), (hver ε₁ ψ₁ gfam hψ₁ hgfam).1] at h1
    rw [h1]
    exact_mod_cast fun h0 => ha0 (Vp.eq_zero _ h0)
  have rQB := readB Q ψ₁ rQ (fun hx => eval_ne_zero_of_seminorm_ne_zero hCy Q hx hQf0)
  have hxaB : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈
      normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I R1)) :=
    le_normalization_adjoin_union_div R1 _ _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (∏ i, c.xA i ^ c.C.α i).2)
  obtain ⟨Wu, hWu⟩ := exists_unit_formalExpansion_monomial_eq_teichmuller_mul hChartLiftP.2.1 hGG
  have hθxa : θ ⟨_, hxaB⟩ = Ideal.Quotient.mk _ (algebraMap (WittVector p O) _
      (WittVector.teichmuller p (∏ i, τ i ^ c.C.α i)) *
        rescaleByTeichmuller r ((Wu : MvPowerSeries (Fin c.n) (WittVector p O)))) := by
    rw [hθR1 _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (∏ i, c.xA i ^ c.C.α i).2) hxaB,
      localizationToDistinguishedQuotient_algebraMap c hJ mP hmPp hu (∏ i, c.xA i ^ c.C.α i), chartToDistinguishedQuotient_eq_mk_rescale c hJ _ c.C.monomial (toQuotient_prod_pow_eq_mk c).symm, hWu, map_mul,
      ← DistinguishedPowerSeriesRescaling.scaleAlgHom_apply r (algebraMap _ _ _), AlgHom.commutes]
  have hxaπ : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F R' :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_pullback_of_dominates hDom hxamem
  have hsep : ∀ R0 ∈ F.X, ∀ R0' ∈ F.X, Dominates R' R0 → Dominates R' R0' → R0 = R0' := by
    intro R0 h0 R0' h0' d0 d0'
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_unique hPt F.var h0 h0' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_of_dominates hcR' d0)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_of_dominates hcR' d0')
  have hRX : ∃ R0 ∈ F.X, Dominates R1 R0 := by
    obtain ⟨J', -, hWeq⟩ := hW
    have hR1W : R1 ∈ W := hVW.1 hR1V
    rw [hWeq] at hR1W
    obtain ⟨R0, hR0, -, -, -, -, -, -, hd0⟩ := hR1W
    exact ⟨R0, hR0, hd0⟩
  have hπR' : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F R' ⊆ spanIn R' {(((∏ i, c.xA i ^ c.C.α i : c.A)) : K)} := by
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_spanIn_pullback (X := F.X) (I := F.π) hsep hDom hRX
    intro x hx
    have hx' := h1 hx
    have hpi : pullback F.X F.π R1 = spanIn R1 {(((∏ i, c.xA i ^ c.C.α i : c.A)) : K)} := c.pi R1 hR1sp
    rw [hpi] at hx'
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_subset (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_subset_spanIn_of_le hDom.1) hx'
  have hInIntrinsicUnitBall := inIntrinsicUnitBall_of_readsThroughBallPoint hCy hv _ θ hψ₁ P Q hΦP (hspX hLQψ) rPB rQB R' hR'B hcR' (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F)
    ⟨_, hxaB⟩ (∏ i, τ i ^ c.C.α i) hChartLiftP.2.1.2.1 hv (rescaleByTeichmuller r ((Wu : MvPowerSeries (Fin c.n) (WittVector p O))))
    ((Units.isUnit Wu).map _) hθxa hxaπ hπR'
  exact ⟨R', hR'V', hInIntrinsicUnitBall⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
