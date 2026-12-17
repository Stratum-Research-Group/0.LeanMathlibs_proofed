import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartLiftQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormsOnTowerCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.VanishingOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

namespace IdealNormPositivityOnBall

variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ}

set_option maxHeartbeats 1600000 in
theorem idealNormPosOfConstantOnBall_of_eqZeroOfVanishesOnBall {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ}
    (F : InvertibleBoundaryVariety Λ K j p t) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hM : ModelProperties Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ)
    (hX : ChartPointExtendsAlongChartMap.{u}) (hBV : EqZeroOfVanishesOnBall Vp F.toEquivariantBoundaryVariety) : IdealNormPosOfConstantOnBall Vp t F.toEquivariantBoundaryVariety := by
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hZF := hZ p κ red e n₀ s t φ hB K j F
  intro hAC V W I hV hW hI hWo P hP rr hr0 hr1 hball
  obtain ⟨⟨hPX, hP1, ⟨R', hR'W, hcR'⟩, hlt0⟩, hlt⟩ := id hP
  obtain ⟨R1, hR1V, -, -, -, -, -, -, hDom⟩ := hWo.1 hR'W
  have hcP1 : IsCenter P R1 := UnitBallSubalgebra.isCenter_of_dominates hcR' hDom
  have hPV : P ∈ boundaryPoints (Vp := Vp) (t := t) F.toEquivariantBoundaryVariety V := ⟨⟨hPX, hP1, ⟨R1, hR1V, hcP1⟩, hlt0⟩, hlt⟩
  obtain ⟨⟨V0, hV0m, hVV0⟩, -, hsncV, -⟩ := id hV
  have h10 := DistinguishedBallCoordinates.one_not_mem_pull_of_untiltIdealNorm_lt_one hM hV0m P hlt R1 (hVV0.1 hR1V) hcP1
  obtain ⟨c, hR1c, -⟩ := hZF V0 V R1 hV0m hVV0 hR1V (hsncV R1 hR1V) h10
  obtain ⟨jl, τ, hChartLiftP⟩ := DistinguishedBallCoordinates.exists_isChartLift_of_isCenter_mem_spec hM hX hAC hCy hV0m hVV0 P hPV R1 hR1V hcP1 c hR1c
  have hdj : IsDistinguished Vp (jl (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C jl τ hChartLiftP.2.1
  haveI := (hCy _ hdj).2.1
  obtain ⟨J, hGG⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C jl).1
  obtain ⟨h, hJ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries Vp c.n c.S c.C jl τ J hChartLiftP.2.1 hGG
  have hrpos : 0 < rr.toNNReal := Real.toNNReal_pos.2 hr0
  obtain ⟨r, hr⟩ := Vp.exists_val rr.toNNReal hrpos (Real.toNNReal_le_one.2 hr1)
  have hr0' : r ≠ 0 := fun h0 => by rw [h0, map_zero] at hr; exact (ne_of_gt hrpos) hr.symm
  set mP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdj c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jl) with hmP
  have hmPp : mP.IsPrime := inferInstance
  have hR1sp : localizationAt c.A mP ∈ spec c.A := ⟨mP, hmPp, rfl⟩
  obtain ⟨SI, -, hSIA, ⟨f, hfS, hf0⟩, hSI⟩ := hI c.A c.chart c.sub
  have hfI : f ∈ I (localizationAt c.A mP) := by rw [hSI _ hR1sp]; exact Submodule.subset_span hfS
  obtain ⟨sf, hsf⟩ := EvaluationAtCenter.exists_toQuotient_eq_mk c ⟨f, hSIA hfS⟩
  by_contra hneg
  have hle0 : untiltIdealNorm V I P ≤ 0 := not_lt.1 hneg
  apply hf0
  have key := hBV (FaithfulSMul.algebraMap_injective Λ K) hAC V hV c jl τ J r sf ⟨f, hSIA hfS⟩ hsf hChartLiftP.2.1 hGG
    hr0' ?_
  · exact congrArg Subtype.val key
  intro ε' ψ' hψ'
  obtain ⟨hb', hrad'⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization.isOpenUnitBallPoint_mul_and_ballRadius_lt hψ' hr0'
  obtain ⟨Q1, -, hcQ1, hLQ1, -⟩ := EvaluationAtCenter.exists_untiltPoint_inUnitBall_of_isOpenUnitBallPoint hCy hChartLiftP hGG hdj hb'
  have hdV' := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C jl τ J _ _ hChartLiftP.2.1 hGG hb').2
  have hin : InBall (p := p) (π := frameBoundaryIdeal F.toEquivariantBoundaryVariety) (U := V) (AlgHom.id Λ K) P Q1 rr.toNNReal true :=
    ⟨c, jl, _, τ, τ, hChartLiftP, hLQ1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ballPointIsNear Vp c.n c.S c.C jl J _ _ hGG hb', by
      simp only [if_true]; rw [hdV', ← hr]; exact hrad'⟩
  have hc1 := hball Q1 hin
  have hle : Q1.seminorm f ≤ untiltIdealNorm V I Q1 := by
    refine le_csSup ⟨1, ?_⟩ ⟨_, c.sub hR1sp, hcQ1, f, hfI, rfl⟩
    rintro x ⟨R, hRV, hcR, g, hg, rfl⟩
    exact (hcR.2 g (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hVV0.2 hI hRV hg)).1
  have hv1 := BallExpansionCoordinates.valuation_eq_untiltNorm_of_mk_eq hCy (DistinguishedQuotient.readsThroughBallPoint_chartToDistinguishedQuotient c hJ hLQ1 hCy ⟨f, hSIA hfS⟩ sf hsf)
    (DistinguishedQuotient.chartToDistinguishedQuotient_eq_mk_rescale c hJ ⟨f, hSIA hfS⟩ sf hsf).symm
  have hsp : Ideal.span {Q1.ξ} = Ideal.span {ψ' (rescaleByTeichmuller r (J (c.C.definingEquation p)))} := by
    rw [EvaluationAtCenter.span_untiltGenerator_eq_span_definingEquation hCy hLQ1]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      DistinguishedPowerSeriesRescaling.scaleAlgHom_apply]
  rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hsp] at hv1
  have hx0 : (untiltNorm Vp (ψ' (rescaleByTeichmuller r (J (c.C.definingEquation p)))) (ψ' (rescaleByTeichmuller r (J sf))) : ℝ) ≤ 0 := by
    rw [← hv1]; linarith
  exact le_antisymm (by exact_mod_cast hx0) zero_le

end IdealNormPositivityOnBall
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
