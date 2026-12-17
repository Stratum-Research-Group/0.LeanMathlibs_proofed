import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SinglyGeneratedTowerIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallAfterLogStep
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.EquivariancePreservation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChainPropertiesOnCubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLiftOfFrobeniusLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem principalAfterTower_and_unitBallEqAfterLogStep (hBI : BallProperties k p κ red sb tb φ) (hD : FrobeniusLiftBase k p κ red sb tb φ) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    (F : EquivariantBoundaryVariety k K j) (hp : F.p = p) (hsc : BoundaryContainsParameters F tb) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots Vp) (hBoundedSeminormsArePullbacks : BoundedSeminormsArePullbacks Vp κ) (om : UntiltPointRel Vp k K tb)
    (eqv : PointSpace k K → Prop) : RadiusTorsorTower.PrincipalAfterTowerOfLogSteps F om eqv κ ∧ RadiusTorsorTower.UnitBallEqAfterLogStep F om eqv := by
  have := hasBoundaryVariety_of_frobeniusLiftBase hD
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red eb nb sb tb φ hD
  have hδ := dimAddPDegreeDescendsAllFrames_of_finiteNormalization k p κ red sb tb φ hFN hD K j F hsc
  obtain ⟨hsp, hsb, h5, hBall, hInUnitBallOfConstNormOnBall, hDS⟩ := hBI hD K j F hp hsc hπ O Vp hAC hBoundedSeminormsArePullbacks om eqv
  exact ⟨towerTopIdealSinglyGenerated_of_regularLogSteps F om eqv HasBoundaryVarietyAxioms.var HasBoundaryVarietyAxioms.idls HasBoundaryVarietyAxioms.model HasBoundaryVarietyAxioms.valuation_point (seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase k p κ red sb tb φ hD)
      (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.principalOfNormPowEqMonomial k hD hFN) HasBoundaryVarietyAxioms.normalizedBlowupIsVariety (radiusHypothesisPersists_of_chartAxioms F om eqv HasBoundaryVarietyAxioms.base HasBoundaryVarietyAxioms.var HasBoundaryVarietyAxioms.idls HasBoundaryVarietyAxioms.normalizedBlowupProperties HasBoundaryVarietyAxioms.model hδ)
      hsp hsb (existsTubePointSameCoherentNormsInUnitBall_of_properties tb Vp F eqv HasBoundaryVarietyAxioms.var HasBoundaryVarietyAxioms.valuation_point HasBoundaryVarietyAxioms.model) hp hsc,
    unitBallEqAfterLogStep_of_constancyPreserved F om eqv HasBoundaryVarietyAxioms.base HasBoundaryVarietyAxioms.var HasBoundaryVarietyAxioms.idls HasBoundaryVarietyAxioms.normalizedBlowupProperties HasBoundaryVarietyAxioms.model hδ h5 hBall hInUnitBallOfConstNormOnBall hDS⟩

theorem logStepTowerEndCondition (hBI : BallProperties k p κ red sb tb φ) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnEquivariantBlowup k) (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) :
    RadiusTorsorTower.ChainPropertiesOnCubeTower k p κ red sb tb φ := by
  intro hD K _ _ _ O _ _ _ V B T _ hGV hBO i r₀ D
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hD
  obtain ⟨h4, h5⟩ := principalAfterTower_and_unitBallEqAfterLogStep k p κ red sb tb φ hBI hD D.X2.F (D.X2.pEq.trans hBO.1) (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hB hBO.2.1 D.X2)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hB (fun R hR => (B.snc R hR).2) D.X2) V hGV.1 hGV.2.1 (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb)
  exact ⟨h4, h5, EquivariancePreservation.equivarianceIsPreservedOver hD hA hb V hGV.2.2.1 (BaseBoundaryVariety.baseInvertibleBoundaryVariety hBO) (some B.N) D.X2 ⟨B.N_pos, B.snc⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
