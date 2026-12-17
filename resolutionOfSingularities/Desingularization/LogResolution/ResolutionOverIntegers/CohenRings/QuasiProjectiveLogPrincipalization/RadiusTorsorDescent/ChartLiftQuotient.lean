import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallPointDistinguishedQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltPointInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallRestrictionToOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallPointNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.NormalizationAdjoinQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltNormConstantCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BallRadiusFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

namespace BallExpansionCoordinates

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem valuation_eq_untiltNorm_of_mk_eq (hCy : UntiltFieldIsValued Vp) {T : Type u} [CommRing T] {n : ℕ} {Φ : MvPowerSeries (Fin n) (WittVector p O)}
    {θ : T →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} {Q : UntiltPoint Vp Λ K t} {x : K} {y : T}
    (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ ψ Q x y) {g : MvPowerSeries (Fin n) (WittVector p O)}
    (hg : Ideal.Quotient.mk _ g = θ y) : Q.seminorm x = untiltNorm Vp Q.ξ (ψ g) := by
  obtain ⟨hx, fx⟩ := hr
  obtain ⟨hO, -, -, -, -, hOC, -⟩ := hCy Q.ξ Q.dist
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.seminorm_eq_untiltFieldNorm_eval Q ⟨x, hx⟩, ← fx g hg, hOC, hO]

end

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure in
set_option maxHeartbeats 1600000 in
theorem exists_subalgebra_quotientHom_of_isChartLift {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → Λ} {j0 : ℕ} (F : EquivariantBoundaryVariety Λ K j0)
    (hM : ModelProperties Λ) (hCy : UntiltFieldIsValued Vp) (V W : PointSpace Λ K) (I : IdealSheaf Λ K) (hV : IsSncInvariantOpen F V) (hI : IsCoherentIdeal V I)
    (hO : IsOpenSubspace W (normalizedBlowup V I)) (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F W) (rr : ℝ)
    (hball : ∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q rr.toNNReal true →
      untiltIdealNorm V I Q = untiltIdealNorm V I P) (hpos : 0 < untiltIdealNorm V I P)
    (c : ZariskiChart p (frameBoundaryIdeal F) V) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (hChartLiftP : IsChartLift c (AlgHom.id Λ K) P j τ) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O))
    (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J) (h : MvPowerSeries (Fin c.n) (WittVector p O))
    (hJ : J (c.C.definingEquation p) = distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) h) (r : O) (hr0 : r ≠ 0) (hr : Vp.v r = rr.toNNReal) :
    ∃ (B R' : Subalgebra Λ K)
      (θ : B →+* MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h)}),
      R' ∈ W ∧ R' ∈ spec B ∧ IsCenter P R' ∧ c.A ≤ B ∧
      (∀ (a : c.A) (ha : (a : K) ∈ B) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
        θ ⟨_, ha⟩ = Ideal.Quotient.mk _ (rescaleByTeichmuller r (J s))) ∧
      ∀ b : B, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P b b := by
  obtain ⟨⟨W0, hW0, hVW⟩, -, -, -⟩ := hV
  have hdj : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hChartLiftP.2.1
  haveI := (hCy _ hdj).2.1
  have hv : Vp.v (∏ i, τ i ^ c.C.α i) < 1 := hChartLiftP.2.1.2.2
  set mP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdj c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c j) with hmP
  have hmPp : mP.IsPrime := inferInstance
  set R1 := localizationAt c.A mP with hR1
  have hcP1 : IsCenter P R1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hChartLiftP hdj
  have hR1sp : R1 ∈ spec c.A := ⟨mP, hmPp, rfl⟩
  have hR1V : R1 ∈ V := c.sub hR1sp
  have hu : ∀ a : c.A, a ∉ mP → IsUnit (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.chartToDistinguishedQuotient c (r := r) hJ a) := by
    intro a ha
    obtain ⟨s, hs⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.exists_toQuotient_eq_mk c a
    rw [hmP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.mem_openUnitBallIdeal_iff hCy c hdj a s hs] at ha
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.isUnit_chartToDistinguishedQuotient_of_untiltNorm_eq_one c hv hGG hJ a s hs
      (le_antisymm ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdj).2.2.2.2.2.1 _) (not_lt.1 ha))
  have hjcc : ((Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n).comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J = j := by
    ext1 s
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller, hGG.1 s]
  have hLPcc : IsChartLift c (AlgHom.id Λ K) P
      (((Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n).comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) τ := by rw [hjcc]; exact hChartLiftP
  have rP : ∀ x : R1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.localizationToDistinguishedQuotient c hJ mP hmPp hu) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P x x :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.readsThroughBallPoint_localizationToDistinguishedQuotient c hJ hLPcc hCy mP hmPp hu
  obtain ⟨⟨-, -, ⟨R', hR'V', hcR'⟩, -⟩, -⟩ := hP
  obtain ⟨R1', hR1'V, f₀, hf₀I, hf₀0, B, hB, hR'B, hDom⟩ := hO.1 hR'V'
  have hR1eq : R1' = R1 := UnitBallSubalgebra.eq_of_isCenter_of_mem (hM.var hW0).1 (hVW.1 hR1'V) (hVW.1 hR1V)
    (UnitBallSubalgebra.isCenter_of_dominates hcR' hDom) hcP1
  subst hR1eq
  obtain ⟨SI, hSIf, hSIA, -, hSI⟩ := hI c.A c.chart c.sub
  have hIR1 : I R1 = spanIn R1 SI := hSI R1 hR1sp
  have hIsub : I R1 ⊆ R1 := fun x hx => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hVW.2 hI hR1V hx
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
  have hR1int : ∀ x : K, IsIntegral R1 x → x ∈ R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.integrallyClosed_localizationAt c.A c.chart.2.2 mP hmPp
  letI := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.isFractionRing_of_forall_eq_div R1 hfrac
  haveI := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.isIntegrallyClosed_of_forall_eq_div R1 hfrac hR1int
  have hBR' : B ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR'B
  have hle0 : ∀ g ∈ I R1, P.seminorm g ≤ P.seminorm f₀ := by
    intro g hg
    have hgB : g / f₀ ∈ B := hB ▸ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.div_mem_normalize_adjoin R1 f₀ (I R1) hg
    have hgR' := hBR' hgB
    have e : g = g / f₀ * f₀ := by field_simp
    rw [e, UnitBallSubalgebra.seminorm_mul P (hcR'.1 hgR') (hcP1.1 hf₀R1)]
    calc P.seminorm (g / f₀) * P.seminorm f₀ ≤ 1 * P.seminorm f₀ :=
          mul_le_mul_of_nonneg_right (hcR'.2 _ hgR').1 (UnitBallSubalgebra.seminorm_nonneg P f₀)
      _ = P.seminorm f₀ := one_mul _
  have huiP : untiltIdealNorm V I P = P.seminorm f₀ := by
    apply le_antisymm
    · apply Real.sSup_le _ (UnitBallSubalgebra.seminorm_nonneg P f₀)
      rintro x ⟨R, hRV, hcR, g, hg, rfl⟩
      have := UnitBallSubalgebra.eq_of_isCenter_of_mem (hM.var hW0).1 (hVW.1 hRV) (hVW.1 hR1V) hcR hcP1
      subst this; exact hle0 g hg
    · refine le_csSup ⟨1, ?_⟩ ⟨R1, hR1V, hcP1, f₀, hf₀I, rfl⟩
      rintro x ⟨R, hRV, hcR, g, hg, rfl⟩
      exact (hcR.2 g (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hVW.2 hI hRV hg)).1
  have hposf : 0 < P.seminorm f₀ := huiP ▸ hpos
  obtain ⟨g00, hg00⟩ := Ideal.Quotient.mk_surjective (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.localizationToDistinguishedQuotient c hJ mP hmPp hu (f 0))
  have hPf0 : P.seminorm f₀ = untiltNorm Vp P.ξ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n g00) := valuation_eq_untiltNorm_of_mk_eq hCy (rP (f 0)) hg00
  obtain ⟨a, ha⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).2.2.2.2.2.2.2.2.1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n g00)
  have hva : (Vp.v a : ℝ) = P.seminorm f₀ := by rw [hPf0, ha]
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at hva; simp at hva; linarith
  have hΦP : Ideal.span {P.ξ} =
      Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h))} := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.span_untiltGenerator_eq_span_definingEquation hCy hChartLiftP, ← DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller, ← hJ, hGG.1]
  have hspX : ∀ {X : UntiltPoint Vp Λ K t}
      {ψX : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
      {τX : Fin c.n → O}, IsChartLift c (AlgHom.id Λ K) X ((ψX.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) τX →
      Ideal.span {X.ξ} = Ideal.span {ψX (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h))} := by
    intro X ψX τX hLX
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.span_untiltGenerator_eq_span_definingEquation hCy hLX]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, hJ, DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries]
  have hpts : ∀ (ε' : Fin c.n → O)
      (ψ' : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : Fin (L.card + 1) → MvPowerSeries (Fin c.n) (WittVector p O)), IsOpenUnitBallPoint Vp ε' ψ' →
      (∀ i, Ideal.Quotient.mk _ (g i) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.localizationToDistinguishedQuotient c hJ mP hmPp hu (f i)) →
      ∀ i, untiltNorm Vp (ψ' (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h))) (ψ' (g i)) ≤ Vp.v a := by
    intro ε' ψ' g hψ' hg i
    obtain ⟨hb', hrad'⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization.isOpenUnitBallPoint_mul_and_ballRadius_lt hψ' hr0
    obtain ⟨Q1, -, hcQ1, hLQ1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.exists_untiltPoint_inUnitBall_of_isOpenUnitBallPoint hCy hChartLiftP hGG hdj hb'
    have hdV' := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C j τ J _ _ hChartLiftP.2.1 hGG hb').2
    have hin : InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q1 rr.toNNReal true :=
      ⟨c, j, _, τ, τ, hChartLiftP, hLQ1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear Vp c.n c.S c.C j J _ _ hGG hb', by
        simp only [if_true]; rw [hdV', ← hr]; exact hrad'⟩
    have hc1 := hball Q1 hin
    have hv1 := valuation_eq_untiltNorm_of_mk_eq hCy (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.readsThroughBallPoint_localizationToDistinguishedQuotient c hJ hLQ1 hCy mP hmPp hu (f i)) (hg i)
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (hspX hLQ1)] at hv1
    have hle : Q1.seminorm (f i) ≤ untiltIdealNorm V I Q1 := by
      refine le_csSup ⟨1, ?_⟩ ⟨R1, hR1V, hcQ1, f i, hfI i, rfl⟩
      rintro x ⟨R, hRV, hcR, g, hg, rfl⟩
      exact (hcR.2 g (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hVW.2 hI hRV hg)).1
    have : (untiltNorm Vp (ψ' (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h))) (ψ' (g i)) : ℝ) ≤ Vp.v a := by
      rw [← hv1, hva, ← huiP, ← hc1]; exact hle
    exact_mod_cast this
  have hcen : ∀ g₀ : MvPowerSeries (Fin c.n) (WittVector p O),
      Ideal.Quotient.mk _ g₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.localizationToDistinguishedQuotient c hJ mP hmPp hu (f 0) →
      untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h)))
        (MvPowerSeries.constantCoeff g₀) = Vp.v a := by
    intro g₀ hg₀
    have h1 := valuation_eq_untiltNorm_of_mk_eq hCy (rP (f 0)) hg₀
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hΦP, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply] at h1
    have : (untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h)))
        (MvPowerSeries.constantCoeff g₀) : ℝ) = Vp.v a := by rw [← h1, hva]; rfl
    exact_mod_cast this
  have hver := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.untiltNorm_eq_of_constantCoeff_eq_of_le (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.localizationToDistinguishedQuotient c hJ mP hmPp hu) hv f a ha0 hpts hcen
  have hf0ne : f 0 ≠ 0 := fun h0 => hf₀0 (congrArg Subtype.val h0)
  obtain ⟨κ, hκ⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.integralClosureLiftsToQuotient Vp c.n (↥R1) (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller r h)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.localizationToDistinguishedQuotient c hJ mP hmPp hu) L.card f a hv ha0 hf0ne hver
  have hf0eq : (f 0 : K) = f₀ := by simp [f]
  subst hB
  rw [← hf0eq] at hR'B
  let θ := κ.comp (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.normalizationToIntegralClosure R1 f hI1)
  have hθR1 : ∀ (x : K) (hx : x ∈ R1) (hxB : x ∈ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪
      (fun g => g / (f 0 : K)) '' I R1))), θ ⟨x, hxB⟩ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.localizationToDistinguishedQuotient c hJ mP hmPp hu ⟨x, hx⟩ := by
    intro x hx hxB
    have e := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.normalizationToIntegralClosure_apply_of_mem R1 f hI1 hx hxB
    have hmem : algebraMap R1 (FractionRing R1) ⟨x, hx⟩ ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.integralClosureAdjoin R1 f := e ▸ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.normalizationToIntegralClosure R1 f hI1 ⟨x, hxB⟩).2
    have e2 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.normalizationToIntegralClosure R1 f hI1 ⟨x, hxB⟩ = ⟨_, hmem⟩ := Subtype.ext e
    show κ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.normalizationToIntegralClosure R1 f hI1 ⟨x, hxB⟩) = _
    rw [e2]; exact hκ _ hmem
  have hf0B : (f 0 : K) ∈ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I R1)) :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.le_normalization_adjoin_union_div R1 _ _ (f 0).2
  haveI hdomP : IsDomain (UntiltRing Vp P.ξ) := (hCy P.ξ P.dist).2.1
  have rPB : ∀ b : normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I R1)),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P b b := by
    have hne : ∀ hx : (f 0 : K) ∈ P.R, P.η ⟨f 0, hx⟩ ≠ 0 :=
      fun hx => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.eval_ne_zero_of_seminorm_pos hCy hx (by rw [hf0eq]; exact hposf)
    intro b
    obtain ⟨M, hM'⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.exists_mul_pow_mem_of_mem_normalize R1 hR1int (f 0).2 hIsub b b.2
    have r1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P ((f 0 : K) ^ M) (⟨f 0, hf0B⟩ ^ M) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.readsThroughBallPoint_congr (rP ⟨(f 0 : K) ^ M, R1.pow_mem (f 0).2 M⟩)
        (by rw [map_pow, hθR1 _ (f 0).2 hf0B, ← map_pow]; rfl)
    have r2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P (b * (f 0 : K) ^ M) (b * ⟨f 0, hf0B⟩ ^ M) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.readsThroughBallPoint_congr (rP ⟨_, hM'⟩)
        (by rw [← hθR1 _ hM' (Subalgebra.mul_mem _ b.2 (Subalgebra.pow_mem _ hf0B M))]; rfl)
    have hne' : P.η ⟨(f 0 : K) ^ M, r1.1⟩ ≠ 0 := by
      have hx0 : (f 0 : K) ∈ P.R := (rP (f 0)).1
      have : (⟨(f 0 : K) ^ M, r1.1⟩ : P.R) = (⟨f 0, hx0⟩ : P.R) ^ M := rfl
      rw [this, map_pow]; exact pow_ne_zero _ (hne hx0)
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.readsThroughBallPoint_of_mul r1 hne' r2 (pow_ne_zero _ (by rw [hf0eq]; exact hf₀0))
  have hAB : c.A ≤ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I R1)) :=
    fun x hx => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NormalizationIntegralClosure.le_normalization_adjoin_union_div R1 _ _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ hx)
  refine ⟨_, R', θ, hR'V', hR'B, hcR', hAB, fun a' ha' s hs => ?_, rPB⟩
  rw [hθR1 _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a'.2) ha', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.localizationToDistinguishedQuotient_algebraMap c hJ mP hmPp hu a', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.chartToDistinguishedQuotient_eq_mk_rescale c hJ a' s hs]

end BallExpansionCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
