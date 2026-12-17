import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogChartRadiusShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallIndependentOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltValuationBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BallSubsetOfJacobianNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupBallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.NearLiftOfChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ChartLiftComposition end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ChartLiftComposition
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization NNReal
universe u

namespace NearbyLifts


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.NearbyLifts.exists_isLift_isNear_of_dim_eq_of_chartDistance_lt (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) {n n' : ℕ} (hn : n = n') {S S' : Type u} [CommRing S]
    [CommRing S'] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (j' : S' →+* WittVector p O)
    (τ' : Fin n' → O) (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n') (WittVector p O))
    (hl' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C' j' τ') (hJ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap C' j' J') (hE0 : ∀ i, MvPowerSeries.constantCoeff (E i) = 0)
    (hE : ∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i)
    (jQ : S →+* WittVector p O) (τQ : Fin n → O) (hlQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C jQ τQ)
    (hNear : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C (j'.comp L.Φ) jQ)
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C (j'.comp L.Φ) jQ < untiltNorm V (j' (C'.definingEquation p)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet hn E) ^ 2) :
    ∃ (jQ' : S' →+* WittVector p O) (τQ' : Fin n' → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C' jQ' τQ' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C' j' jQ' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C' j' jQ' * untiltNorm V (j' (C'.definingEquation p)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet hn E) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C (j'.comp L.Φ) jQ ∧
      Ideal.span {jQ' (C'.definingEquation p)} = Ideal.span {jQ (C.definingEquation p)} ∧
      ∀ s, jQ' (L.Φ s) - jQ s ∈ Ideal.span {jQ (C.definingEquation p)} := by
  subst hn
  have e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet rfl E = Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet]
  rw [e] at hd ⊢
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts.exists_isLift_isNear_of_chartDistance_lt_sq V hAC C C' L j' τ' J' E hl' hJ' hE0 hE jQ τQ hlQ hNear hd

end NearbyLifts

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.NearbyLifts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ChartLiftComposition Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.NearLifts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ChartLiftComposition Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ballLemmaForJacobian_of_ballIndependentOfChartOnSncOpen {Λ K : Type u} [CommRing Λ] {mm : ℕ} {tt : Fin mm → Λ} [Field K] [Algebra Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BallIndependentOfChartOnSncOpen Vp tt F) (hPt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.LiftThroughLogLiftIsChartLift Vp tt F)
    (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.InUnitBallOfInChartBall Vp tt F) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.BallLemmaForJacobian Vp tt F := by
  intro hAC V W hV hW hWV P hP a hJ Q hQ
  obtain ⟨c, c', hn, L, j', τ', J', E, hAle, hσ, hLP', hGG, hE0, hE, ha⟩ := hJ
  obtain ⟨τ1, hChartLiftP⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLiftComposition.isLiftOf_comp_logLift c c' L hAle (fun a s h => hσ a a.2 (hAle a.2) s h) hLP'
  set m := untiltNorm Vp (j' (c'.C.definingEquation p)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet hn E) with hm
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp
  have hm1 : m ≤ 1 := NewtonApproximation.untiltNorm_le_one hN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c'.n c'.S c'.C j' τ' hLP'.2.1) _
  have hsq : (a ^ 2).toNNReal = m ^ 2 := by rw [ha, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ zero_le hm1
  obtain ⟨jQ, τQ, hLQ, hNear, hd⟩ := hB hAC V hV c P Q (j'.comp L.Φ) τ1 (a ^ 2).toNNReal true hChartLiftP
    (by rw [hsq]; exact hm2) (fun h => by cases h) hQ
  simp only [↓reduceIte, hsq] at hd
  have hmpos : 0 < m := by
    by_contra h0
    have : m = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [this] at hd; simp at hd
  have step : ∀ (jQ : c.S →+* WittVector p O) (τQ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) Q jQ τQ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C (j'.comp L.Φ) jQ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C (j'.comp L.Φ) jQ < m ^ 2 →
      ∃ (jQ' : c'.S →+* WittVector p O) (τQ' : Fin c'.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c' (AlgHom.id Λ K) Q jQ' τQ' ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c'.C j' jQ' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c'.C j' jQ' * m ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C (j'.comp L.Φ) jQ := by
    intro jQ τQ hLQ hNear hd
    obtain ⟨jQ', τQ', hl', hSC', hdd, hsp, hcg⟩ :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.NearbyLifts.exists_isLift_isNear_of_dim_eq_of_chartDistance_lt Vp hAC hn c.C c'.C L j' τ' J' E hLP'.2.1 hGG hE0 hE jQ τQ hLQ.2.1 hNear hd
    exact ⟨jQ', τQ', hPt hAC V W hV hW hWV c c' L hAle hσ Q jQ τQ hLQ jQ' τQ' hl' hsp hcg, hSC', hdd⟩
  obtain ⟨jQ', τQ', hLQ', hSC', hdd⟩ := step jQ τQ hLQ hNear hd
  have hlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c'.C j' jQ' < m := by
    by_contra h
    have h1 : m * m ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c'.C j' jQ' * m := mul_le_mul_of_nonneg_right (not_lt.1 h) zero_le
    have := lt_of_le_of_lt (h1.trans hdd) hd
    rw [sq] at this; exact lt_irrefl _ this
  refine ⟨hU hAC W hW P hP Q ⟨c', j', jQ', τ', τQ', hLP', hLQ', hSC', ?_⟩, fun r ha0 hQr => ?_⟩
  · simp only [↓reduceIte]; exact lt_of_lt_of_le hlt hm1
  · have key : ∀ (jQ₂ : c'.S →+* WittVector p O) (τQ₂ : Fin c'.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c' (AlgHom.id Λ K) Q jQ₂ τQ₂ →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c'.C j' jQ₂ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c'.C j' jQ₂ * m ≤ r.toNNReal →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := W) (AlgHom.id Λ K) P Q (r / a).toNNReal false := by
      intro jQ₂ τQ₂ h1 h2 h3
      refine ⟨c', j', jQ₂, τ', τQ₂, hLP', h1, h2, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.le_div_of_mul_le_of_pos hmpos h3
    rcases lt_or_ge r.toNNReal (m ^ 2) with hr | hr
    · obtain ⟨jQ₂, τQ₂, hLQ₂, hSC₂, hd₂⟩ := hB hAC V hV c P Q (j'.comp L.Φ) τ1 r.toNNReal false hChartLiftP
        (hr.le.trans hm2) (fun _ => lt_of_lt_of_le hr hm2) hQr
      simp only [Bool.false_eq_true, ↓reduceIte] at hd₂
      obtain ⟨jQ₂', τQ₂', h1, h2, h3⟩ := step jQ₂ τQ₂ hLQ₂ hSC₂ (lt_of_le_of_lt hd₂ hr)
      exact key jQ₂' τQ₂' h1 h2 (h3.trans hd₂)
    · exact key jQ' τQ' hLQ' hSC' (hdd.trans (hd.le.trans hr))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
