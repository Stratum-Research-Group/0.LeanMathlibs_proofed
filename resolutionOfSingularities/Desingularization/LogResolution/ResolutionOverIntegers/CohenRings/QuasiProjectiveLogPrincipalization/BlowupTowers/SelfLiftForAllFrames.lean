import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalityOfNormPowEq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ClosedRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SelfLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

namespace CommonStableModel

def zariskiChartOfSubset {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {π : IdealSheaf Λ K} {U U' : PointSpace Λ K}
    (c : ZariskiChart p π U) (h : U ⊆ U') : ZariskiChart p π U' :=
  { c with sub := c.sub.trans h }

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb mt : ℕ} (sb : Fin eb → k) (tb : Fin mt → k) (φ : k →+* k)

theorem ballAgreesOnCommonOpen_of_selfLiftForAllFrames (hFN : FiniteNormalization k) (hRS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hSL : FrameSelfLift.SelfLiftForAllFrames k p κ red sb tb φ) : BallAgreesOnCommonOpen k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ Vp j F eqv hp hsc1 hAC V V' O' T r₀ hV hV' hOV hOV' P hP Q b hb
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hBR
  have hMod := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨W, hW, hVW⟩ := hV.1
  obtain ⟨W', hW', hV'W'⟩ := hV'.1
  have vW : IsNormalVariety W := (hMod.var hW).1
  have vW' : IsNormalVariety W' := (hMod.var hW').1
  obtain ⟨R₀, hR₀O, hcP⟩ := hP.1.2.2.1
  have hPV : P ∈ boundaryPoints (Vp := Vp) (t := tb) F V := BoundaryPointsSupremum.boundaryPoints_mono F hOV.1 hP
  obtain ⟨c, jj, jj', τ, τ', hjP, hjQ, hsc, hd⟩ := hb
  have d1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jj τ hjP.2.1
  have d2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jj' τ' hjQ.2.1
  have hc1 := EvaluationAtCenter.isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hjP d1
  have hcQ := EvaluationAtCenter.isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hjQ d2
  rw [← EvaluationAtCenter.openUnitBallIdeal_eq_of_hasSameCenter hCy c (EvaluationAtCenter.hasSameCenter_of_near hsc d2) d1 d2,
    PointShadow.isCenter_unique hPt vW (hVW.1 (c.sub ⟨_, inferInstance, rfl⟩)) (hVW.1 (hOV.1 hR₀O)) hc1 hcP] at hcQ
  refine ⟨⟨R₀, hR₀O, hcP, hcQ⟩, ?_⟩
  obtain ⟨c', j2, τ2, -, hj2⟩ := hSL K j F O Vp hBR (FaithfulSMul.algebraMap_injective k K)
    hp hsc1 hAC O' V hOV (fun R hR => hV.2.1 R (hOV.1 hR)) P hP R₀ hR₀O hcP
  have hr : (untiltIdealNorm V T P).toNNReal < 1 := by
    rw [Real.toNNReal_lt_one]; exact BallSeminorm.untiltIdealNorm_lt_one_of_mem_boundaryPoints hV hPV
  obtain ⟨j3, τ3, hj3, hsc3, hd3⟩ := hRS K K p O Vp hAC hCy (frameBoundaryIdeal F) V
    (fun R hR R' hR' O₁ hO₁ d d' => vW.2 R (hVW.1 hR) R' (hVW.1 hR') O₁ hO₁ d d') (AlgHom.id k K)
    (zariskiChartOfSubset c' hOV.1) P Q j2 τ2 (untiltIdealNorm V T P).toNNReal b hj2 hr.le (fun _ => hr) ⟨c, jj, jj', τ, τ', hjP, hjQ, hsc, hd⟩
  have hTeq : untiltIdealNorm V' T P = untiltIdealNorm V T P := by
    rw [BoundaryPointsSupremum.untiltIdealNorm_eq_sSup_of_isCenter hPt vW' hV'W'.1 (hOV'.1 hR₀O) hcP, BoundaryPointsSupremum.untiltIdealNorm_eq_sSup_of_isCenter hPt vW hVW.1 (hOV.1 hR₀O) hcP]
  rw [hTeq]
  exact ⟨zariskiChartOfSubset c' hOV'.1, j2, j3, τ2, τ3, hj2, hj3, hsc3, hd3⟩

theorem existsCommonStableModelOverOpen_of_selfLiftForAllFrames (hFN : FiniteNormalization k) (hRS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hSL : FrameSelfLift.SelfLiftForAllFrames k p κ red sb tb φ) :
    FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O]
    [CharP O p] [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V tb B T → IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B → ∀ (i r₀ : ℕ) (D : RadiusTorsorTower.RadiusTorsorFrame T i r₀),
    StablePrincipalization.ExistsCommonStableModelOverOpen D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb) κ :=
  existsCommonStableModelOverOpen_of_ballAgreesOnCommonOpen k p κ red sb tb φ hFN (ballAgreesOnCommonOpen_of_selfLiftForAllFrames k p κ red sb tb φ hFN hRS hSL) (normalizedBlowupsAgreeOfNormPowEq_of_finiteNormalization k p κ red sb tb φ hFN)
    (isPrincipalAtOfNormPowEq_of_finiteNormalization k p κ red sb tb φ hFN)

end CommonStableModel
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
