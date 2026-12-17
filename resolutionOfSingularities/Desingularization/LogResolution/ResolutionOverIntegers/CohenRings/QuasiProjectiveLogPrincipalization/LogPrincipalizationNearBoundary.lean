import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PrincipalBoundaryReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.SncPrincipalizingModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.NormalizedBlowupQuasiProjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.TransferPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTowerLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MonomialVisibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GoodBallPointGermAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.FrobeniusLiftMonomialBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.FrobeniusLiftFamilyExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GoodPerfectValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.ToricLocalStep
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.EmptyGerm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem logPrincipalizationNearBoundary_of_toricChartProperties (hExistsToricChartOfPrincipal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties Λ) (hTG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartGaussNormSupermultiplicative Λ)
    (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ) (hZ : OrderReductionOnBalls.ExistsZariskiChartAt Λ) (hLL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsLogLiftAtBoundaryPoint Λ)
    (hRS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hSeenMonomially : OrderReductionOnBalls.SeenMonomiallyOfCommonOpen Λ t) (hFB : BaseGermFills Λ p κ red s t φ) :
    LogPrincipalizationNearBoundaryOfWindows Λ p κ red s t φ := by
  intro hB hBaseConds hB0 hT _hTo hOf hNF hFN hW hTW
  obtain ⟨hB2, _hEXT, hEQ, hOC, hEquivClosedUnderBlowup, hGX, hGB, hSncBoundary⟩ := hBaseConds
  obtain ⟨_hG1, _hG2, _hG4, _hST, _hSTp, hLa, hLd, hD3, hES, hA, hD2, _hGam⟩ := hB2
  have hPX : NormSphereGermHasLeaflessFamilyExtension Λ p κ red s t φ := normSphereGermHasLeaflessFamilyExtension_of_toric Λ p κ red s t φ hFN hB0 hT hOf hEQ hD3 hTW hTor hZ hLL hRS
  have hPB : BaseGermHasFamilyExtension Λ p κ red s t φ :=
    baseGermHasFamilyExtension_of_toricClosingProperties Λ p κ red s t φ hFN hB0 hT hLa hA hEquivClosedUnderBlowup hES hD2 hEQ hD3 hW hTor hSeenMonomially hZ hLL hRS
  have hEm : BaseGermEventuallyEmpty Λ p κ red s t φ := by
    have := hB.isNoetherianRing_of_frobeniusLiftBase; have := hB.isDomain; have := hB.charZero; have : Fact (NormalizationFinite Λ) := ⟨hNF⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.exists_empty_germ Λ p
  have hSLX : LocalSncPrincipalization.UniformLocalSncPrincipalization Λ p κ red s t φ := LocalSncPrincipalization.localStepOnAllFrames_of_toric Λ p κ red s t φ hNF hT
  have hJ00 : BaseGermJoinsAtLevelZero Λ p κ red s t φ := PrincipalBoundaryReduction.baseGermJoinsAtLevelZero_of_baseGermFills Λ p κ red s t φ hGB hSncBoundary hEm hPB hFB
  have hGP : ExistsPointRealizingMonomialBound Λ t := existsPointRealizingMonomialBound_of_frobeniusLiftBase hB hFN hExistsToricChartOfPrincipal hTM hTG
  have hPrincipalBoundaryGermAxioms : PrincipalBoundaryGermConditions Λ p κ red s t φ := PrincipalBoundaryGermAxioms.principalBoundaryGermConditions_of_exists_point Λ p κ red s t φ hGP hT.psTransGen
  have hBaseGermAxiomsHold : BaseGermConditions Λ p κ red s t φ := GoodBallPointGermAxioms.germAxioms_of_goodBallPoint Λ p κ red s t φ hT.isLogRegular_cube hT.psTransGen hGP
  have hExistsCubeTower : ExistsCubeTower Λ p t := CubeTower.existsCubeTower_of_overCube hB hFN hOC
  have hNormSphereGermHasJoinAtBase : NormSphereGermHasJoinAtBase Λ p κ red s t φ :=
    (LocalSncPrincipalization.joinDominatesOfJoinAtOrigin_of_normalizationFinite hNF (NormalizedBlowupQuasiProjective.normalizedBlowupPreservesQuasiProjective_of_frobeniusLiftBase hNF hB) hLd hSLX hGX) hB hExistsCubeTower hBaseGermAxiomsHold
      (GoodModelExistence.goodPerfectValuationExistsOfAdmissible Λ p κ red s t φ) hJ00
  have hEP : LogPrincipalizationOfPrincipalBoundary Λ p κ red s t φ :=
    PrincipalBoundaryReduction.logPrincipalizationOfPrincipalBoundary_of_normSphereGerm Λ p κ red s t φ hNF hPrincipalBoundaryGermAxioms hGX hPX hNormSphereGermHasJoinAtBase (sncPrincipalizingModelsExist_of_toricClosingProperties Λ p κ red s t φ hNF hT)
  exact PrincipalBoundaryReduction.reducesToPrincipalBoundary Λ p κ red s t φ hEP

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundary
