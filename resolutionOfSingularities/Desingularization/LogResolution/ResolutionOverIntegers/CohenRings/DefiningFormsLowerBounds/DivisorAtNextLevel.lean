import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.EquivariantResolutionOfWindows
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.SncStructureNearBlowupTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWideWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorAtNextLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerDescentAtFullLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FormIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsNonempty
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SupportCenteredInChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AdmissibleUntiltField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.ZariskiChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularLocusOpenness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.RegularSystemOfParametersOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsDivisorAtNextLevel_of_existsBasicOpenIsSncAt (hSN : FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsBasicOpenIsSncAt Λ t) : ExistsDivisorAtNextLevel Λ p κ red s t φ := fun hB =>
  existsDivisorAtNextLevel_of_hasOpenRegularLocus Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularLocusOpenOfBase p Λ κ red e m s t φ hB) (hSN hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.regularSystemOfParametersOpen_of_regularLocusOpen hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularLocusOpenOfBase p Λ κ red e m s t φ hB)) hB

theorem equivariantResolutionOfWindows_of_wideWindow (hZE : FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartOfNatCastNeZero Λ) (hPL : LowerBoundAtUntiltPoint Λ p κ red s t φ)
    (hS5 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.IdealMonomialOnTorsorResolutionOfWideWindow Λ p κ red s t φ) (hTor : FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t) (hD2 : TorusQuotientNormalizedBlowupIsLogRegular Λ p κ red s t φ) :
    EquivariantResolutionOfWindows Λ p κ red s t φ := by
  intro _hB2 hB0 _hTo hOf hNF hFN _hFS _hJP _hLC _hIS _hW hWideWindow _hE hB
  have hTPZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ t := hB0.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact existsSncStructureNearOfClosedEmbedding_of_tower Λ p κ red s t φ
    (fun hB => existsBlowupTorsorTower_of_frobeniusLiftBase_parameterTorsor Λ p κ red s t φ hB hFN (hTor hB).radiusTorsorI hB) (existsLocalDefiningForms Λ p κ red s t φ) (existsInitialLevel Λ p κ red s t φ)
    (pullbackFormIdealLowerBound_of_lowerBoundAtUntiltPoint Λ p κ red s t φ (formIdeal_isIdeal_and_norm_eq_max Λ p κ red s t φ) (UnitJacobianMinor.existsUnitJacobianMinor_of_regularLocusOpenOfBase Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularLocusOpenOfBase p)) (existsCentredChart Λ p κ red s t φ)
      (support_isCentredInChart_of_center Λ p κ red s t φ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.existsUniformCokernelBound_of_existsStrictChart Λ p κ red s t φ (hZE hB) hFN) hOf (AdmissibleUntiltField.existsAdmissibleUntiltField p)
      (pullbackFormIdealPrincipal Λ p κ red s t φ) (liftPointProperties Λ p κ red s t φ) (liftsNonempty Λ p κ red s t φ) hPL)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.existsNextFrameWithOrder_of_wideWindow Λ p κ red s t φ hS5 hWideWindow (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) hNF
      (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB)) (hTor hB).radiusTorsorI hOf)
    (existsDivisorAtNextLevel_of_existsBasicOpenIsSncAt Λ p κ red s t φ fun hB => (hTor hB).sncNbhd) (towerDescendsAtFullLevel Λ p κ red s t φ)
    (towerSncStructureDescends_of_toricPrincipalization Λ p κ red s t φ hFN hNF hTPZ hD2) (existsSncStructureNearOfBlowupTube_of_normalizationFinite Λ p κ red s t φ hNF) hB

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows
